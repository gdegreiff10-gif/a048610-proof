import A048610.Gauss

/-!
# Relating the direct count `c` to `R`, and elementary reductions

* `R_eq_c`: for odd `m`, `R m = 8 * c m + 4 * [m is a square]` (orbit counting).
* `c_sq_mul`: `c (d² k) = c k` when every solution of `x² + y² = d² k` has `d ∣ x, y`;
  applied with `d = 2` and with `d = q` a prime `≡ 3 (mod 4)`.
* `c_two_mul`: for odd `s`, `c (2 s) = c s + [s is a square]`.
-/

namespace A048610

attribute [local instance] Classical.propDecidable

/-! ### The finset counted by `c` -/

/-- The set of pairs counted by `c`. -/
def cset (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m)

lemma c_eq_card (m : ℕ) : c m = (cset m).card := rfl

lemma mem_cset {m : ℕ} {p : ℕ × ℕ} :
    p ∈ cset m ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m := by
  simp only [cset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, -⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hx : p.1 ≤ p.1 ^ 2 := Nat.le_self_pow two_ne_zero _
    have hy : p.2 ≤ p.2 ^ 2 := Nat.le_self_pow two_ne_zero _
    exact ⟨⟨⟨h1, by omega⟩, by omega, by omega⟩, h2, h3⟩

lemma c_zero : c 0 = 0 := by decide

lemma c_one : c 1 = 0 := by decide

/-! ### Scaling -/

lemma c_sq_mul {d k : ℕ} (hd : 0 < d)
    (h : ∀ x y : ℕ, x ^ 2 + y ^ 2 = d ^ 2 * k → d ∣ x ∧ d ∣ y) : c (d ^ 2 * k) = c k := by
  rw [c_eq_card, c_eq_card]
  symm
  apply Finset.card_nbij (fun p => (d * p.1, d * p.2))
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_coe, mem_cset] at hp ⊢
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨by nlinarith, Nat.mul_le_mul_left _ h2, by rw [← h3]; ring⟩
  · rintro ⟨x, y⟩ - ⟨x', y'⟩ - hxy
    simp only [Prod.mk.injEq] at hxy ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_left hd hxy.1, Nat.eq_of_mul_eq_mul_left hd hxy.2⟩
  · rintro ⟨X, Y⟩ hp
    simp only [Finset.mem_coe, mem_cset] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := h _ _ h3
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.mem_coe, mem_cset]
    have hd2 : 0 < d ^ 2 := by positivity
    refine ⟨?_, Nat.le_of_mul_le_mul_left h2 hd, ?_⟩
    · rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp at h1
      · exact hx
    · apply Nat.eq_of_mul_eq_mul_left hd2; rw [← h3]; ring

lemma two_dvd_of_sq_add_sq {x y k : ℕ} (h : x ^ 2 + y ^ 2 = 2 ^ 2 * k) : 2 ∣ x ∧ 2 ∣ y := by
  rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' y with ⟨b, rfl | rfl⟩
  · exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  all_goals ring_nf at h; omega

lemma c_four_mul (k : ℕ) : c (4 * k) = c k := by
  have := c_sq_mul (d := 2) (k := k) (by norm_num) (fun x y h => two_dvd_of_sq_add_sq h)
  simpa using this

lemma int_dvd_of_dvd_sq_add_sq {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) {x y : ℤ}
    (h : (q : ℤ) ∣ x ^ 2 + y ^ 2) : (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y := by
  have := Fact.mk hq
  have hpr := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q hq3
  have hd : (q : GaussianInt) ∣ ⟨x, y⟩ * star (⟨x, y⟩ : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, norm_eq]
    obtain ⟨k, hk⟩ := h
    refine ⟨(k : GaussianInt), ?_⟩
    simp only at hk ⊢
    rw [hk]; push_cast; ring
  have hcast : (q : GaussianInt) = ((q : ℤ) : GaussianInt) := by simp
  rcases hpr.dvd_or_dvd hd with h1 | h1
  · rw [hcast, Zsqrtd.intCast_dvd] at h1
    simpa using h1
  · rw [hcast, Zsqrtd.intCast_dvd] at h1
    simp only [Zsqrtd.re_star, Zsqrtd.im_star, dvd_neg] at h1
    exact h1

lemma dvd_of_sq_add_sq {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) {x y k : ℕ}
    (h : x ^ 2 + y ^ 2 = q * k) : q ∣ x ∧ q ∣ y := by
  have h' : (q : ℤ) ∣ (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := ⟨k, by exact_mod_cast h⟩
  obtain ⟨hx, hy⟩ := int_dvd_of_dvd_sq_add_sq hq hq3 h'
  exact ⟨Int.natCast_dvd_natCast.mp hx, Int.natCast_dvd_natCast.mp hy⟩

lemma c_sq_mul_of_mod_four_eq_three {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) (k : ℕ) :
    c (q ^ 2 * k) = c k :=
  c_sq_mul hq.pos (fun x y h => dvd_of_sq_add_sq hq hq3 (k := q * k) (by rw [h]; ring))

/-! ### Doubling an odd number -/

lemma c_two_mul {s : ℕ} (hs : s % 2 = 1) :
    c (2 * s) = c s + if IsSquare s then 1 else 0 := by
  rw [c_eq_card, c_eq_card]
  have hsplit : cset (2 * s) = (cset (2 * s)).filter (fun p => p.1 < p.2 ∨ p.1 = p.2) := by
    ext p
    simp only [Finset.mem_filter, iff_self_and]
    intro hp; rw [mem_cset] at hp; omega
  rw [hsplit, Finset.filter_or, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr (fun p _ h1 h2 => by omega))]
  congr 1
  · -- pairs with `x < y` correspond to pairs for `s`
    symm
    apply Finset.card_nbij (fun p => (p.2 - p.1, p.2 + p.1))
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_coe, mem_cset, Finset.coe_filter, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := hp
      have huv : u < v := by
        rcases Nat.lt_or_ge u v with h | h
        · exact h
        · have : u = v := by omega
          subst this; omega
      obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h2
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [show u + w - u = w by omega, ← h3]; ring
    · rintro ⟨u, v⟩ hp ⟨u', v'⟩ hp' h
      simp only [Finset.mem_coe, mem_cset] at hp hp'
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_coe, mem_cset, Finset.coe_filter, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
      obtain ⟨u, hu⟩ : ∃ u, y = x + 2 * u := by
        rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩ <;>
          rcases Nat.even_or_odd' y with ⟨b, rfl | rfl⟩
        · exact ⟨b - a, by omega⟩
        · ring_nf at h3; omega
        · ring_nf at h3; omega
        · exact ⟨b - a, by omega⟩
      subst hu
      refine ⟨(u, x + u), ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_cset]
        refine ⟨by omega, by omega, ?_⟩
        ring_nf at h3 ⊢; omega
      · simp only [Prod.mk.injEq]; omega
  · -- pairs with `x = y`
    by_cases hsq : IsSquare s
    · obtain ⟨t, rfl⟩ := hsq
      rw [if_pos ⟨t, rfl⟩, Finset.card_eq_one]
      refine ⟨(t, t), ?_⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, mem_cset, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, -, h3⟩, hxy⟩
        subst hxy
        have : x ^ 2 = t ^ 2 := by nlinarith
        have := (Nat.pow_left_injective two_ne_zero) this
        exact ⟨this, this⟩
      · rintro ⟨hx, hy⟩
        rw [hx, hy]
        refine ⟨⟨?_, le_rfl, by ring⟩, rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | hx
        · simp at hs
        · exact hx
    · rw [if_neg hsq, Finset.card_eq_zero]
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, mem_cset, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨-, -, h3⟩ rfl
      exact hsq ⟨x, by nlinarith⟩

/-! ### Orbit counting: `R m = 8 c m + 4 [m square]` for odd `m` -/

lemma card_filter_comp (s : Finset GaussianInt) (g h : GaussianInt → GaussianInt)
    (hgh : ∀ z, h (g z) = z) (hhg : ∀ z, g (h z) = z) (hs : ∀ z, g z ∈ s ↔ z ∈ s)
    (P : GaussianInt → Prop) [DecidablePred P] :
    (s.filter (fun z => P (g z))).card = (s.filter P).card := by
  apply Finset.card_nbij' g h
  · intro z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨(hs z).mpr hz.1, hz.2⟩
  · intro z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz ⊢
    refine ⟨?_, by rw [hhg]; exact hz.2⟩
    rw [← hs, hhg]; exact hz.1
  · intro z _; exact hgh z
  · intro z _; exact hhg z

lemma card_filter_or {s : Finset GaussianInt} {P Q : GaussianInt → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ z ∈ s, P z → ¬ Q z) :
    (s.filter (fun z => P z ∨ Q z)).card = (s.filter P).card + (s.filter Q).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr h)]

/-- Rotation by `-i`, its inverse, and the swap `x + y i ↦ y + x i`. -/
def rot (z : GaussianInt) : GaussianInt := ⟨z.im, -z.re⟩
def rot' (z : GaussianInt) : GaussianInt := ⟨-z.im, z.re⟩
def swap (z : GaussianInt) : GaussianInt := ⟨z.im, z.re⟩

lemma mem_gset_rot {m : ℕ} (z : GaussianInt) : rot z ∈ gset m ↔ z ∈ gset m := by
  simp only [mem_gset, norm_eq, rot]; ring_nf

lemma mem_gset_rot' {m : ℕ} (z : GaussianInt) : rot' z ∈ gset m ↔ z ∈ gset m := by
  simp only [mem_gset, norm_eq, rot']; ring_nf

lemma mem_gset_neg {m : ℕ} (z : GaussianInt) : -z ∈ gset m ↔ z ∈ gset m := by
  simp only [mem_gset, norm_eq, Zsqrtd.re_neg, Zsqrtd.im_neg]; ring_nf

lemma mem_gset_swap {m : ℕ} (z : GaussianInt) : swap z ∈ gset m ↔ z ∈ gset m := by
  simp only [mem_gset, norm_eq, swap]; ring_nf

/-- The closed first quadrant minus the imaginary axis. -/
def H0 (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im

lemma card_gset_eq_four_mul {m : ℕ} (hm : 0 < m) :
    (gset m).card = 4 * ((gset m).filter H0).card := by
  have e1 := card_filter_comp (gset m) rot rot' (fun z => by simp [rot, rot'])
    (fun z => by simp [rot, rot']) mem_gset_rot H0
  have e2 := card_filter_comp (gset m) (fun z => -z) (fun z => -z) (fun z => by simp)
    (fun z => by simp) mem_gset_neg H0
  have e3 := card_filter_comp (gset m) rot' rot (fun z => by simp [rot, rot'])
    (fun z => by simp [rot, rot']) mem_gset_rot' H0
  have hall : gset m = (gset m).filter
      (fun z => H0 z ∨ H0 (rot z) ∨ H0 (-z) ∨ H0 (rot' z)) := by
    ext z
    simp only [Finset.mem_filter, iff_self_and]
    intro hz
    rw [mem_gset, norm_eq] at hz
    have hz0 : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra h; push_neg at h; rw [h.1, h.2] at hz; simp at hz; omega
    simp only [H0, rot, rot', Zsqrtd.re_neg, Zsqrtd.im_neg]
    omega
  have hall' := congrArg Finset.card hall
  rw [hall', card_filter_or, card_filter_or, card_filter_or, e1, e2, e3]
  · ring
  all_goals intro z _; simp only [H0, rot, rot', Zsqrtd.re_neg, Zsqrtd.im_neg]; omega

lemma card_axis {m : ℕ} (hm : 0 < m) :
    ((gset m).filter (fun z => 0 < z.re ∧ z.im = 0)).card = if IsSquare m then 1 else 0 := by
  by_cases hsq : IsSquare m
  · obtain ⟨t, rfl⟩ := hsq
    rw [if_pos ⟨t, rfl⟩, Finset.card_eq_one]
    have ht : 0 < t := by rcases Nat.eq_zero_or_pos t with rfl | h <;> simp_all
    refine ⟨⟨t, 0⟩, ?_⟩
    ext z
    simp only [Finset.mem_filter, mem_gset, norm_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [h3] at h1; push_cast at h1
      have : z.re = t := by nlinarith
      exact Zsqrtd.ext this h3
    · rintro rfl
      simp only [pow_two]; push_cast
      exact ⟨by ring, by exact_mod_cast ht, trivial⟩
  · rw [if_neg hsq, Finset.card_eq_zero]
    ext z
    simp only [Finset.mem_filter, mem_gset, norm_eq, Finset.notMem_empty, iff_false, not_and]
    rintro h1 h2 h3
    rw [h3] at h1
    apply hsq
    refine ⟨z.re.toNat, ?_⟩
    have : (z.re.toNat : ℤ) = z.re := Int.toNat_of_nonneg h2.le
    have : ((z.re.toNat * z.re.toNat : ℕ) : ℤ) = (m : ℤ) := by
      push_cast; rw [this, ← h1]; ring
    exact_mod_cast this.symm

lemma card_open_quadrant {m : ℕ} (hm : m % 2 = 1) :
    ((gset m).filter (fun z => 0 < z.re ∧ 0 < z.im)).card = 2 * c m := by
  have hsplit : (gset m).filter (fun z => 0 < z.re ∧ 0 < z.im) =
      (gset m).filter (fun z => (0 < z.re ∧ z.re < z.im) ∨ (0 < z.im ∧ z.im < z.re)) := by
    apply Finset.filter_congr
    intro z hz
    rw [mem_gset, norm_eq] at hz
    have hne : z.re ≠ z.im := by
      intro h
      rw [h] at hz
      have : (m : ℤ) % 2 = 1 := by exact_mod_cast hm
      generalize z.im ^ 2 = t at hz
      omega
    omega
  rw [hsplit, card_filter_or (fun z _ h1 h2 => by omega)]
  have hswap := card_filter_comp (gset m) swap swap (fun z => by simp [swap])
    (fun z => by simp [swap]) mem_gset_swap (fun z => 0 < z.re ∧ z.re < z.im)
  simp only [swap] at hswap
  have h2 : ((gset m).filter (fun z => 0 < z.im ∧ z.im < z.re)).card =
      ((gset m).filter (fun z => 0 < z.re ∧ z.re < z.im)).card := by
    convert hswap using 2
    ext z
    exact Iff.rfl
  rw [h2]
  have hc : ((gset m).filter (fun z => 0 < z.re ∧ z.re < z.im)).card = c m := by
    rw [c_eq_card]
    symm
    apply Finset.card_nbij (fun p => (⟨p.1, p.2⟩ : GaussianInt))
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_coe, mem_cset, Finset.coe_filter, Set.mem_ofPred_eq, mem_gset,
        norm_eq] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := hp
      have hxy : x < y := by
        rcases Nat.lt_or_ge x y with h | h
        · exact h
        · have : x = y := by omega
          subst this; omega
      refine ⟨by exact_mod_cast h3, by exact_mod_cast h1, by exact_mod_cast hxy⟩
    · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
      simp only [Zsqrtd.mk.injEq, Nat.cast_inj] at h
      simp [h.1, h.2]
    · intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_gset, norm_eq] at hz
      obtain ⟨h3, h1, h2⟩ := hz
      refine ⟨(z.re.toNat, z.im.toNat), ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_cset]
        refine ⟨by omega, by omega, ?_⟩
        have := Int.toNat_of_nonneg h1.le
        have := Int.toNat_of_nonneg (h1.trans h2).le
        have : (((z.re.toNat ^ 2 + z.im.toNat ^ 2 : ℕ)) : ℤ) = m := by
          push_cast; simp only [*]
        exact_mod_cast this
      · simp only
        ext <;> simp <;> omega
  rw [hc]; ring

/-- **Bridge.** For odd `m`, `R m = 8 c m + 4 [m is a square]`. -/
lemma R_eq_c {m : ℕ} (hm : m % 2 = 1) : R m = 8 * c m + 4 * if IsSquare m then 1 else 0 := by
  have hm0 : 0 < m := by omega
  rw [R, card_gset_eq_four_mul hm0]
  have hsplit : (gset m).filter H0 = (gset m).filter
      (fun z => (0 < z.re ∧ z.im = 0) ∨ (0 < z.re ∧ 0 < z.im)) := by
    apply Finset.filter_congr; intro z _; simp only [H0]; omega
  rw [hsplit, card_filter_or (fun z _ h1 h2 => by omega), card_axis hm0,
    card_open_quadrant hm]
  ring

end A048610
