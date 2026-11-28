import A048610.Statement

/-!
# Counting Gaussian integers of a given norm

`R m` is the number of `z : GaussianInt` with norm `m`, i.e. the number of `(x, y) ∈ ℤ²` with
`x² + y² = m`. The main result is `R_pow_mul`: for a prime `p ≡ 1 (mod 4)` with `p ∤ k`,
`R (p ^ e * k) = (e + 1) * R k`.
-/

namespace A048610

open GaussianInt

lemma norm_eq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

/-- The finite set of Gaussian integers of norm `m`. -/
def gset (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter
    (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = m)).map
    ⟨fun p => (⟨p.1, p.2⟩ : GaussianInt), fun a b h => by
      simp only [Zsqrtd.mk.injEq] at h; exact Prod.ext h.1 h.2⟩

lemma mem_gset {m : ℕ} {z : GaussianInt} : z ∈ gset m ↔ z.norm = m := by
  rw [norm_eq]
  constructor
  · intro h
    simp only [gset, Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
    obtain ⟨⟨x, y⟩, ⟨-, hxy⟩, rfl⟩ := h
    exact hxy
  · intro h
    simp only [gset, Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨(z.re, z.im), ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h⟩, rfl⟩ <;>
      nlinarith [sq_nonneg (z.re - 1), sq_nonneg (z.re + 1), sq_nonneg (z.im - 1),
        sq_nonneg (z.im + 1), sq_nonneg z.re, sq_nonneg z.im]

/-- The number of Gaussian integers of norm `m`. -/
def R (m : ℕ) : ℕ := (gset m).card

lemma R_one : R 1 = 4 := by
  rw [R, gset, Finset.card_map]; decide

attribute [local instance] Classical.propDecidable


/-! ### Gaussian primes above a prime `p ≡ 1 (mod 4)` -/

lemma irreducible_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (h : π.norm = p) : Irreducible π := by
  refine irreducible_iff.mpr ⟨?_, fun a b hab => ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff, h]; simpa using hp.one_lt.ne'
  · have hn : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, h, Int.natAbs_natCast]
    rcases Nat.prime_mul_iff.mp (hn ▸ hp) with ⟨-, hb⟩ | ⟨-, ha⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)

lemma prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (h : π.norm = p) : Prime π :=
  irreducible_iff_prime.mp (irreducible_of_norm_prime hp h)

lemma prime_ne_sq {p : ℕ} (hp : p.Prime) (a : ℤ) : (p : ℤ) ≠ a ^ 2 := by
  intro h
  have h' : p = a.natAbs * a.natAbs := by
    have : ((a.natAbs * a.natAbs : ℕ) : ℤ) = a ^ 2 := by
      push_cast; rw [abs_mul_abs_self]; ring
    exact_mod_cast h.trans this.symm
  rw [h'] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Nat.not_prime_one (h2 ▸ h1)

lemma prime_ne_two_sq {p : ℕ} (hp4 : p % 4 = 1) (a : ℤ) : (p : ℤ) ≠ 2 * a ^ 2 := by
  intro h
  have : (p : ℤ) % 4 = 1 := by exact_mod_cast hp4
  generalize a ^ 2 = t at h
  omega

section SplitPrime

variable {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p)
include hab

/-- `π = a + b i` and `π' = a - b i` with `π π' = p`. -/
lemma pi_mul_pi' : (⟨a, b⟩ : GaussianInt) * ⟨a, -b⟩ = (p : GaussianInt) := by
  ext <;> simp <;> nlinarith

lemma norm_pi : (⟨a, b⟩ : GaussianInt).norm = p := by rw [norm_eq]; simpa using hab

lemma norm_pi' : (⟨a, -b⟩ : GaussianInt).norm = p := by rw [norm_eq]; simpa using hab

include hp hp4 in
lemma not_pi'_dvd_pi : ¬ (⟨a, -b⟩ : GaussianInt) ∣ ⟨a, b⟩ := by
  rintro ⟨u, hu⟩
  have hn := congrArg Zsqrtd.norm hu
  rw [Zsqrtd.norm_mul, norm_pi hab, norm_pi' hab, norm_eq] at hn
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hu1 : u.re ^ 2 + u.im ^ 2 = 1 := by nlinarith
  have hre := congrArg Zsqrtd.re hu
  have him := congrArg Zsqrtd.im hu
  simp at hre him
  have h1 : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
  have h2 : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.re]
  have hr : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hi : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hi1, hi2⟩ := hi
  interval_cases hur : u.re <;> interval_cases hui : u.im <;> simp at hu1
  all_goals first
    | (have h0 : b = 0 := by linarith
       exact prime_ne_sq hp a (by rw [← hab, h0]; ring))
    | (have h0 : a = 0 := by linarith
       exact prime_ne_sq hp b (by rw [← hab, h0]; ring))
    | (have h0 : a = b := by linarith
       exact prime_ne_two_sq hp4 b (by rw [← hab, h0]; ring))
    | (have h0 : a = -b := by linarith
       exact prime_ne_two_sq hp4 b (by rw [← hab, h0]; ring))

include hp in
lemma pi_or_pi'_dvd {z : GaussianInt} {n : ℕ} (hz : z.norm = (p * n : ℕ)) :
    (⟨a, b⟩ : GaussianInt) ∣ z ∨ (⟨a, -b⟩ : GaussianInt) ∣ z := by
  have hpr := prime_of_norm_prime hp (norm_pi hab)
  have hd : (⟨a, b⟩ : GaussianInt) ∣ z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, hz]
    refine ⟨⟨a, -b⟩ * n, ?_⟩
    rw [← mul_assoc, pi_mul_pi' hab]; push_cast; ring
  rcases hpr.dvd_or_dvd hd with h | ⟨w, hw⟩
  · exact Or.inl h
  · refine Or.inr ⟨star w, ?_⟩
    have := congrArg star hw
    rw [star_star, star_mul'] at this
    rw [this]; congr 1

include hp hp4 in
lemma p_dvd_of_pi_pi' {z : GaussianInt} (h1 : (⟨a, b⟩ : GaussianInt) ∣ z)
    (h2 : (⟨a, -b⟩ : GaussianInt) ∣ z) : (p : GaussianInt) ∣ z := by
  obtain ⟨w, rfl⟩ := h1
  have hpr' := prime_of_norm_prime hp (norm_pi' hab)
  rcases hpr'.dvd_or_dvd h2 with h | ⟨v, rfl⟩
  · exact absurd h (not_pi'_dvd_pi hp hp4 hab)
  · exact ⟨v, by rw [← pi_mul_pi' hab]; ring⟩

end SplitPrime

/-! ### Multiplying by a fixed Gaussian integer -/

/-- If `N(π) = d > 0`, the elements of norm `d * n` divisible by `π` are exactly `π * w`
with `N(w) = n`. -/
lemma card_filter_dvd {π : GaussianInt} {d : ℕ} (hπ : π.norm = d) (hd : 0 < d) (n : ℕ) :
    ((gset (d * n)).filter (fun z => π ∣ z)).card = R n := by
  have hπ0 : π ≠ 0 := by
    rintro rfl; simp at hπ; omega
  symm
  apply Finset.card_nbij (fun w => π * w)
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, mem_gset] at hw ⊢
    refine ⟨?_, dvd_mul_right _ _⟩
    rw [Zsqrtd.norm_mul, hπ, hw]; push_cast; ring
  · intro w _ w' _ h
    exact mul_left_cancel₀ hπ0 h
  · intro z hz
    simp only [Finset.coe_filter, mem_gset, Set.mem_ofPred_eq] at hz
    obtain ⟨hz, w, rfl⟩ := hz
    refine ⟨w, ?_, rfl⟩
    simp only [Finset.mem_coe, mem_gset]
    rw [Zsqrtd.norm_mul, hπ] at hz
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast at hz
    exact mul_left_cancel₀ hd' hz

/-- The basic identity `R(p n) + #{z : N z = p n, p ∣ z} = 2 R(n)`. -/
lemma R_mul_add_aux {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = p) (n : ℕ) :
    R (p * n) + ((gset (p * n)).filter (fun z => (p : GaussianInt) ∣ z)).card = 2 * R n := by
  have hA := card_filter_dvd (norm_pi hab) hp.pos n
  have hB := card_filter_dvd (norm_pi' hab) hp.pos n
  have hU : (gset (p * n)).filter (fun z => (⟨a, b⟩ : GaussianInt) ∣ z) ∪
      (gset (p * n)).filter (fun z => (⟨a, -b⟩ : GaussianInt) ∣ z) = gset (p * n) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases pi_or_pi'_dvd hp hab (mem_gset.mp h) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hI : (gset (p * n)).filter (fun z => (⟨a, b⟩ : GaussianInt) ∣ z) ∩
      (gset (p * n)).filter (fun z => (⟨a, -b⟩ : GaussianInt) ∣ z) =
      (gset (p * n)).filter (fun z => (p : GaussianInt) ∣ z) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, h1⟩, -, h2⟩
      exact ⟨h, p_dvd_of_pi_pi' hp hp4 hab h1 h2⟩
    · rintro ⟨h, h'⟩
      rw [← pi_mul_pi' hab] at h'
      exact ⟨⟨h, dvd_trans (dvd_mul_right _ _) h'⟩, h, dvd_trans (dvd_mul_left _ _) h'⟩
  have hUI := Finset.card_union_add_card_inter
    ((gset (p * n)).filter (fun z => (⟨a, b⟩ : GaussianInt) ∣ z))
    ((gset (p * n)).filter (fun z => (⟨a, -b⟩ : GaussianInt) ∣ z))
  rw [hU, hI, hA, hB] at hUI
  rw [R, hUI]; ring

lemma R_mul_add {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    R (p * n) + ((gset (p * n)).filter (fun z => (p : GaussianInt) ∣ z)).card = 2 * R n := by
  have := Fact.mk hp
  obtain ⟨a', b', hab'⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  exact R_mul_add_aux hp hp4 (a := (a' : ℤ)) (b := (b' : ℤ)) (by exact_mod_cast hab') n

lemma filter_p_dvd_eq_empty {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : ¬ p ∣ n) :
    (gset (p * n)).filter (fun z => (p : GaussianInt) ∣ z) = ∅ := by
  ext z
  simp only [Finset.mem_filter, mem_gset, Finset.notMem_empty, iff_false, not_and]
  rintro hz ⟨w, rfl⟩
  apply hn
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast] at hz
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast at hz
  have : (n : ℤ) = p * w.norm := by
    apply mul_left_cancel₀ hp0; linarith
  have : (p : ℤ) ∣ n := ⟨_, this⟩
  exact_mod_cast this

lemma R_mul_of_not_dvd {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) {n : ℕ} (hn : ¬ p ∣ n) :
    R (p * n) = 2 * R n := by
  have := R_mul_add hp hp4 n
  rw [filter_p_dvd_eq_empty hp hn, Finset.card_empty] at this
  omega

lemma R_mul_mul {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (k : ℕ) :
    R (p * (p * k)) + R k = 2 * R (p * k) := by
  have h := R_mul_add hp hp4 (p * k)
  have hc := card_filter_dvd (π := (p : GaussianInt)) (d := p * p)
    (by rw [Zsqrtd.norm_natCast]; push_cast; ring) (Nat.mul_pos hp.pos hp.pos) k
  rw [← mul_assoc] at h ⊢
  omega

/-- **Key counting lemma.** For a prime `p ≡ 1 (mod 4)` with `p ∤ k`,
`R (p ^ e * k) = (e + 1) * R k`. -/
lemma R_pow_mul {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) {k : ℕ} (hk : ¬ p ∣ k) (e : ℕ) :
    R (p ^ e * k) = (e + 1) * R k := by
  suffices h : ∀ e, R (p ^ e * k) = (e + 1) * R k ∧ R (p ^ (e + 1) * k) = (e + 2) * R k from
    (h e).1
  intro e
  induction e with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [pow_one, R_mul_of_not_dvd hp hp4 hk]
  | succ e ih =>
    refine ⟨ih.2, ?_⟩
    have h := R_mul_mul hp hp4 (p ^ e * k)
    have e1 : p * (p * (p ^ e * k)) = p ^ (e + 1 + 1) * k := by ring
    have e2 : p * (p ^ e * k) = p ^ (e + 1) * k := by ring
    rw [e1, e2, ih.1, ih.2] at h
    linarith

/-- All prime factors are `≡ 1 (mod 4)`. -/
def Good (k : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ k → q % 4 = 1

lemma Good.of_dvd {k l : ℕ} (hk : Good k) (hl : l ∣ k) : Good l :=
  fun q hq hql => hk q hq (dvd_trans hql hl)

lemma four_le_R {k : ℕ} (hk : 0 < k) (hg : Good k) : 4 ≤ R k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge 1 k with h1 | h1
    · set p := k.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp4 : p % 4 = 1 := hg _ hp (Nat.minFac_dvd k)
      obtain ⟨e, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
      have hk'0 : 0 < k' := Nat.pos_of_ne_zero (by rintro rfl; simp at hkk; omega)
      have he : e ≠ 0 := by
        rintro rfl; simp at hkk; exact hk' (hkk ▸ Nat.minFac_dvd k)
      have hlt : k' < k := by
        have : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he _)
        rw [hkk]; nlinarith
      have := ih k' hlt hk'0 (hg.of_dvd (hkk ▸ dvd_mul_left _ _))
      rw [hkk, R_pow_mul hp hp4 hk' e]
      nlinarith
    · have : k = 1 := by omega
      subst this; rw [R_one]

end A048610
