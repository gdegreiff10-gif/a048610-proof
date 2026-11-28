import A048610.Bridge

/-!
# McEachen's conjecture on OEIS A048610

**Theorem** (`a048610_mod_ten`). Assume Breusch's theorem (`BreuschHypothesis`). For every
`n ≥ 3`, the least `m` with `c m ≥ n` (i.e. the least `m` that is a sum of two positive squares
in at least `n` ways) satisfies `m % 10 = 5`.

The proof follows `README.md`: Lemma 2 (reductions), Lemma 4 (the minimiser is odd) and
Lemma 5 (the minimiser is divisible by 5). Lemma 1 is replaced by the exact counting results
`R_pow_mul` (in `Gauss.lean`) and `R_eq_c`, `c_four_mul`, `c_sq_mul_of_mod_four_eq_three`,
`c_two_mul` (in `Bridge.lean`).
-/

namespace A048610

/-! ### Squares and factorizations -/

lemma isSquare_pow_mul_iff {p k e : ℕ} (hp : p.Prime) (hk : ¬ p ∣ k) :
    IsSquare (p ^ e * k) ↔ Even e ∧ IsSquare k := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero p)
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hkp : k.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hk
  rw [Nat.isSquare_iff_even_factorization, Nat.isSquare_iff_even_factorization]
  simp only [Nat.factorization_mul hpe hk0, hp.factorization_pow, Finsupp.coe_add,
    Pi.add_apply, Finsupp.single_apply]
  constructor
  · intro h
    have he := h p hp
    simp only [if_true, hkp, add_zero] at he
    refine ⟨he, fun r hr => ?_⟩
    have := h r hr
    by_cases hpr : p = r
    · subst hpr; simp [hkp]
    · simpa [hpr] using this
  · rintro ⟨he, h⟩ r hr
    by_cases hpr : p = r
    · subst hpr; simpa [hkp] using he
    · simpa [hpr] using h r hr

lemma not_isSquare_prime_mul {q r : ℕ} (hq : q.Prime) (hr : ¬ q ∣ r) : ¬ IsSquare (q * r) := by
  have := isSquare_pow_mul_iff (e := 1) hq hr
  rw [pow_one] at this
  rw [this]
  simp

lemma odd_of_dvd {a b : ℕ} (hb : b % 2 = 1) (h : a ∣ b) : a % 2 = 1 := by
  obtain ⟨c, rfl⟩ := h
  have := Nat.odd_mul.mp (Nat.odd_iff.mpr hb)
  exact Nat.odd_iff.mp this.1

lemma odd_mul' {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 :=
  Nat.odd_iff.mp (Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr ha, Nat.odd_iff.mpr hb⟩)

/-! ### Lemma 2: reductions -/

section Minimal

variable {n m : ℕ} (hm : IsLeast {m : ℕ | n ≤ c m} m)
include hm

lemma pos_of_isLeast (hn : 1 ≤ n) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · have := hm.1; simp only [Set.mem_ofPred_eq, c_zero] at this; omega
  · exact h

lemma not_four_dvd (hn : 1 ≤ n) : ¬ 4 ∣ m := by
  rintro ⟨k, rfl⟩
  have h0 := pos_of_isLeast hm hn
  have : 4 * k ≤ k := hm.2 (show n ≤ c k by rw [← c_four_mul]; exact hm.1)
  omega

lemma not_dvd_of_mod_four_eq_three (hn : 1 ≤ n) {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) :
    ¬ q ∣ m := by
  rintro ⟨k, rfl⟩
  have hc : 0 < c (q * k) := by have := hm.1; simp only [Set.mem_ofPred_eq] at this; omega
  rw [c_eq_card, Finset.card_pos] at hc
  obtain ⟨⟨x, y⟩, hxy⟩ := hc
  rw [mem_cset] at hxy
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := dvd_of_sq_add_sq hq hq3 hxy.2.2
  have hqk : q ∣ k := by
    have h := hxy.2.2
    have : q * (q * (a ^ 2 + b ^ 2)) = q * k := by rw [← h]; ring
    exact ⟨_, (Nat.eq_of_mul_eq_mul_left hq.pos this).symm⟩
  obtain ⟨l, rfl⟩ := hqk
  have h0 := pos_of_isLeast hm hn
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · simp at h0
    · exact h
  have : q * (q * l) ≤ l := hm.2 (show n ≤ c l by
    rw [← c_sq_mul_of_mod_four_eq_three hq hq3 l]
    have := hm.1
    simp only [Set.mem_ofPred_eq] at this
    convert this using 2; ring)
  have h2 := hq.two_le
  have : 2 * (2 * l) ≤ q * (q * l) := Nat.mul_le_mul h2 (Nat.mul_le_mul_right l h2)
  omega

/-- An odd minimiser has only prime factors `≡ 1 (mod 4)`. -/
lemma good_of_odd (hn : 1 ≤ n) {s : ℕ} (hs : s % 2 = 1) (hsm : s ∣ m) : Good s := by
  intro q hq hqs
  rcases hq.eq_two_or_odd with h | h
  · subst h; omega
  · have : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases this with h4 | h4
    · exact h4
    · exact absurd (dvd_trans hqs hsm) (not_dvd_of_mod_four_eq_three hm hn hq h4)

/-- If the minimiser is even, it is `2 s` with `s` an odd square. -/
lemma even_case (hn : 1 ≤ n) (heven : m % 2 = 0) :
    ∃ s, m = 2 * s ∧ s % 2 = 1 ∧ IsSquare s := by
  obtain ⟨s, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero heven
  have h4 := not_four_dvd hm hn
  have hs : s % 2 = 1 := by
    by_contra h
    exact h4 ⟨s / 2, by omega⟩
  refine ⟨s, rfl, hs, ?_⟩
  by_contra hsq
  have h0 := pos_of_isLeast hm hn
  have : 2 * s ≤ s := hm.2 (show n ≤ c s by
    have := hm.1
    simp only [Set.mem_ofPred_eq, c_two_mul hs, if_neg hsq] at this
    omega)
  omega

/-! ### Lemma 4: the minimiser is odd -/

lemma odd_of_isLeast (hB : BreuschHypothesis) (hn : 3 ≤ n) : m % 2 = 1 := by
  by_contra hodd
  obtain ⟨s, rfl, hs, hsq⟩ := even_case hm (by omega) (by omega)
  have hg : Good s := good_of_odd hm (by omega) hs (dvd_mul_left _ _)
  have hc2 : c (2 * s) = c s + 1 := by rw [c_two_mul hs, if_pos hsq]
  have hRs : R s = 8 * c s + 4 := by rw [R_eq_c hs, if_pos hsq]
  have hmn : n ≤ c (2 * s) := hm.1
  have hs1 : s ≠ 1 := by rintro rfl; rw [hc2, c_one] at hmn; omega
  have hs0 : s ≠ 0 := by omega
  -- `p` = the largest prime factor of `s`
  have hne : s.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  set p := s.primeFactors.max' hne with hpdef
  have hpP : p ∈ s.primeFactors := Finset.max'_mem _ _
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpP
  have hps : p ∣ s := Nat.dvd_of_mem_primeFactors hpP
  have hmax : ∀ r, r.Prime → r ∣ s → r ≤ p := fun r hr hrs =>
    Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hr, hrs, hs0⟩)
  have hp4 : p % 4 = 1 := hg p hp hps
  -- `s = p ^ (2 f) * k` with `p ∤ k`
  obtain ⟨f, hf⟩ := (Nat.isSquare_iff_even_factorization.mp hsq) p hp
  obtain ⟨k, hk, hsk⟩ : ∃ k, ¬ p ∣ k ∧ s = p ^ (2 * f) * k := by
    refine ⟨s / p ^ s.factorization p, Nat.not_dvd_ordCompl hp hs0, ?_⟩
    have e := Nat.ordProj_mul_ordCompl_eq_self s p
    rw [show 2 * f = s.factorization p by omega]
    exact e.symm
  have hf1 : 1 ≤ f := by
    have := hp.factorization_pos_of_dvd hs0 hps
    omega
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hsk; omega)
  have hks : k ∣ s := hsk ▸ dvd_mul_left _ _
  have hkodd : k % 2 = 1 := odd_of_dvd hs hks
  have hRk : 4 ≤ R k := four_le_R hk0 (hg.of_dvd hks)
  have hRs' : R s = (2 * f + 1) * R k := by rw [hsk, R_pow_mul hp hp4 hk]
  -- choose a prime `q ≡ 1 (mod 4)` not dividing `s`, using Breusch
  obtain ⟨q, hq, hq4, hqs, hpq, hqbound⟩ : ∃ q, q.Prime ∧ q % 4 = 1 ∧ ¬ q ∣ s ∧ p < q ∧
      (q < 2 * p ∨ (p = 5 ∧ q = 13)) := by
    by_cases h7 : 7 ≤ p
    · obtain ⟨q, hq, hq4, h1, h2⟩ := hB p h7
      exact ⟨q, hq, hq4, fun hqs => by have := hmax q hq hqs; omega, h1, Or.inl h2⟩
    · have h5 : p = 5 := by have := hp.two_le; omega
      exact ⟨13, by norm_num, by norm_num, fun h => by have := hmax 13 (by norm_num) h; omega,
        by omega, Or.inr ⟨h5, rfl⟩⟩
  have hqp : q ≠ p := by omega
  have hqk : ¬ q ∣ k := fun h => hqs (hsk ▸ dvd_mul_of_dvd_right h _)
  have hqpk : ∀ j, ¬ q ∣ p ^ j * k := by
    intro j h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
    · exact hqk h
  have hpodd : p % 2 = 1 := by omega
  have hqodd : q % 2 = 1 := by omega
  -- the contradiction with minimality
  have key : ∀ M, M % 2 = 1 → ¬ IsSquare M → R s + 4 ≤ R M → M < 2 * s → False := by
    intro M hM hMsq hR hlt
    have hcM : R M = 8 * c M := by rw [R_eq_c hM, if_neg hMsq]; ring
    have : n ≤ c M := by omega
    have := hm.2 this
    omega
  rcases Nat.lt_or_ge f 2 with hf2 | hf2
  · -- Case B: `f = 1`
    obtain rfl : f = 1 := by omega
    by_cases hp5 : p = 5
    · -- then `s = 25`, and `c 50 = 2 < 3`
      have hk1 : k = 1 := by
        by_contra hk1
        have hr := Nat.minFac_prime hk1
        have hrk := Nat.minFac_dvd k
        have h1 := hg k.minFac hr (dvd_trans hrk hks)
        have h2 := hmax _ hr (dvd_trans hrk hks)
        have h3 := hr.two_le
        have : k.minFac = p := by omega
        exact hk (this ▸ hrk)
      rw [hk1, R_one] at hRs'
      omega
    · have hq2 : q < 2 * p := by
        rcases hqbound with h | ⟨h, -⟩
        · exact h
        · exact absurd h hp5
      apply key (q * (p ^ 1 * k))
      · exact odd_mul' hqodd (odd_mul' (by rw [pow_one]; exact hpodd) hkodd)
      · exact not_isSquare_prime_mul hq (hqpk 1)
      · rw [R_mul_of_not_dvd hq hq4 (hqpk 1), R_pow_mul hp hp4 hk]
        omega
      · rw [hsk]
        have : q * (p * k) < 2 * p * (p * k) :=
          Nat.mul_lt_mul_of_pos_right hq2 (Nat.mul_pos hp.pos hk0)
        calc q * (p ^ 1 * k) = q * (p * k) := by ring
          _ < 2 * p * (p * k) := this
          _ = 2 * (p ^ (2 * 1) * k) := by ring
  · -- Case A: `f ≥ 2`
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    have hq2 : q < 2 * p ^ 2 := by
      rcases hqbound with h | ⟨h1, h2⟩
      · nlinarith [hp.two_le]
      · rw [h1, h2]; norm_num
    apply key (q * (p ^ (2 * g + 2) * k))
    · exact odd_mul' hqodd (odd_mul' (Nat.odd_iff.mp ((Nat.odd_iff.mpr hpodd).pow)) hkodd)
    · exact not_isSquare_prime_mul hq (hqpk _)
    · rw [R_mul_of_not_dvd hq hq4 (hqpk _), R_pow_mul hp hp4 hk]
      rw [hRs']
      nlinarith
    · rw [hsk]
      have hA : 0 < p ^ (2 * g + 2) * k := Nat.mul_pos (pow_pos hp.pos _) hk0
      have : q * (p ^ (2 * g + 2) * k) < 2 * p ^ 2 * (p ^ (2 * g + 2) * k) :=
        Nat.mul_lt_mul_of_pos_right hq2 hA
      calc q * (p ^ (2 * g + 2) * k) < 2 * p ^ 2 * (p ^ (2 * g + 2) * k) := this
        _ = 2 * (p ^ (2 * (g + 2)) * k) := by ring

/-! ### Lemma 5: the minimiser is divisible by 5 -/

lemma five_dvd_of_isLeast (hn : 1 ≤ n) (hodd : m % 2 = 1) : 5 ∣ m := by
  by_contra h5
  have hg : Good m := good_of_odd hm hn hodd dvd_rfl
  have hmn : n ≤ c m := hm.1
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by rintro rfl; rw [c_one] at hmn; omega
  set p := m.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hm1
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp4 : p % 4 = 1 := hg p hp hpm
  have hp5 : p ≠ 5 := fun h => h5 (h ▸ hpm)
  have hp_gt : 5 < p := by have := hp.two_le; omega
  obtain ⟨e, k, hk, hmk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have he : e ≠ 0 := by
    rintro rfl; simp at hmk; exact hk (hmk ▸ hpm)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hmk; omega)
  have hkm : k ∣ m := hmk ▸ dvd_mul_left _ _
  have hk5 : ¬ 5 ∣ k := fun h => h5 (dvd_trans h hkm)
  have hkodd : k % 2 = 1 := odd_of_dvd hodd hkm
  have hMlt : 5 ^ e * k < m := by
    rw [hmk]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hp_gt he) hk0
  have hModd : (5 ^ e * k) % 2 = 1 :=
    odd_mul' (Nat.odd_iff.mp ((Nat.odd_iff.mpr (by norm_num : 5 % 2 = 1)).pow)) hkodd
  have hR : R (5 ^ e * k) = R m := by
    rw [hmk, R_pow_mul (by norm_num) (by norm_num) hk5, R_pow_mul hp hp4 hk]
  have hc : c (5 ^ e * k) = c m := by
    have h1 := R_eq_c hModd
    have h2 := R_eq_c hodd
    by_cases hsq : Even e ∧ IsSquare k
    · rw [if_pos ((isSquare_pow_mul_iff (by norm_num) hk5).mpr hsq)] at h1
      rw [hmk, if_pos ((isSquare_pow_mul_iff hp hk).mpr hsq)] at h2
      rw [← hmk] at h2
      omega
    · rw [if_neg (fun h => hsq ((isSquare_pow_mul_iff (by norm_num) hk5).mp h))] at h1
      rw [hmk, if_neg (fun h => hsq ((isSquare_pow_mul_iff hp hk).mp h))] at h2
      rw [← hmk] at h2
      omega
  have := hm.2 (show n ≤ c (5 ^ e * k) by rw [hc]; exact hmn)
  omega

end Minimal

/-! ### The theorem -/

/-- **McEachen's conjecture (OEIS A048610), assuming Breusch's theorem.**
For every `n ≥ 3`, the least `m` such that `x² + y² = m` has at least `n` solutions with
`0 < x ≤ y` leaves remainder `5` when divided by `10`. -/
theorem a048610_mod_ten (hB : BreuschHypothesis) {n : ℕ} (hn : 3 ≤ n) {m : ℕ}
    (hm : IsLeast {m : ℕ | n ≤ c m} m) : m % 10 = 5 := by
  have h1 := odd_of_isLeast hm hB hn
  have h5 := five_dvd_of_isLeast hm (by omega) h1
  omega

/-- For every `n` there is some `m` with `c m ≥ n` (namely `c (5 ^ (2 n)) = n`), so the least
such `m` exists. This needs no hypothesis. -/
lemma c_five_pow (n : ℕ) : c (5 ^ (2 * n)) = n := by
  have hodd : (5 ^ (2 * n)) % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_iff.mpr (by norm_num : 5 % 2 = 1)).pow)
  have h := R_eq_c hodd
  have hsq : IsSquare (5 ^ (2 * n)) := ⟨5 ^ n, by ring⟩
  rw [if_pos hsq] at h
  have hR := R_pow_mul (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (2 * n)
  rw [mul_one, R_one] at hR
  omega

theorem exists_isLeast (n : ℕ) : ∃ m, IsLeast {m : ℕ | n ≤ c m} m := by
  have h : ∃ m, n ≤ c m := ⟨5 ^ (2 * n), (c_five_pow n).ge⟩
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩

end A048610

/-! The main theorem uses only Lean's standard axioms; Breusch enters as the hypothesis `hB`. -/
#print axioms A048610.a048610_mod_ten
#print axioms A048610.exists_isLeast
