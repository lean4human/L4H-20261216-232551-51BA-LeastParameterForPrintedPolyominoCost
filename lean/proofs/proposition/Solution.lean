import Target

private theorem remainder_bounds {x : ℝ} (hx : 2 ≤ x) :
    x + 1 / (3 * x) ≤ (x + 1) * (x ^ 2 - 1) /
      (x ^ 2 + x - Real.sqrt (2 * x + 2)) := by
  let s := Real.sqrt (2 * x + 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * x + 2 := Real.sq_sqrt (by linarith)
  have hs : 2 ≤ s := by nlinarith
  have hsx : s ≤ x + 1 := by
    nlinarith [sq_nonneg (x - 2), mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 2 by linarith)]
  let den := x ^ 2 + x - s
  have hd : 0 < den := by dsimp [den]; nlinarith
  have he : (x + 1) * (x ^ 2 - 1) - x * den = x * s - (x + 1) := by
    dsimp [den]
    ring
  have hr : x - 1 ≤ (x + 1) * (x ^ 2 - 1) - x * den := by
    rw [he]
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hs)]
  have hd' : den ≤ 3 * x * (x - 1) := by
    dsimp [den]
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hx)]
  apply (le_div_iff₀ hd).mpr
  rw [add_mul]
  have hr' : 1 / (3 * x) * den ≤ x - 1 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by linarith : 0 < 3 * x)).mpr (by simpa [mul_comm] using hd')
  linarith

private theorem remainder_upper {x : ℝ} (hx : 3 ≤ x) :
    (x + 1) * (x ^ 2 - 1) / (x ^ 2 + x - Real.sqrt (2 * x + 2)) < x + 1 / 2 := by
  let s := Real.sqrt (2 * x + 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * x + 2 := Real.sq_sqrt (by linarith)
  have hsx : s ≤ x + 1 := by nlinarith [sq_nonneg (x - 1)]
  have hd : 0 < x ^ 2 + x - s := by nlinarith
  have hsq : ((x + 1) * (x + 2)) ^ 2 - ((2 * x + 1) * s) ^ 2 =
      (x + 1) * (x ^ 2 * (x - 3) + 2) := by
    simp only [mul_pow, hs2]
    ring
  have hp : 0 < (x + 1) * (x ^ 2 * (x - 3) + 2) := by
    exact mul_pos (by linarith) (by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)])
  have hlt : (2 * x + 1) * s < (x + 1) * (x + 2) := by
    have h1 : 0 ≤ (2 * x + 1) * s := mul_nonneg (by linarith) hs0
    have h2 : 0 ≤ (x + 1) * (x + 2) := by positivity
    nlinarith
  apply (div_lt_iff₀ hd).mpr
  nlinarith only [hlt]


private theorem cost_at_top {n : ℕ} (hn : 5 ≤ n) :
    printedCost37327 n (n - 2) = n ^ 2 + 2 := by
  let k := n - 2
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hnk : n - k = 2 := by dsimp [k]; omega
  have hn' : n = k + 2 := by dsimp [k]; omega
  have hkr : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have hlo := remainder_bounds (show 2 ≤ (k : ℝ) by linarith)
  have hup := remainder_upper hkr
  have hp : 0 < 1 / (3 * (k : ℝ)) := by positivity
  have hfloor : ⌊stripRatio37327 k * (2 : ℝ)⌋₊ = 2 * k := by
    have hnon : 0 ≤ stripRatio37327 k * (2 : ℝ) := by
      unfold stripRatio37327
      linarith
    apply (Nat.floor_eq_iff hnon).mpr
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    unfold stripRatio37327
    constructor <;> linarith
  change printedCost37327 n k = _
  rw [printedCost37327, hnk, Nat.cast_ofNat, hfloor, hn']
  ring

private theorem optimizer_large {n : ℕ} (hn : 5 ≤ n) : n < 4 * leastOptimizer37327 n := by
  let costs := {u : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 2 ∧ printedCost37327 n k = u}
  have hc : costs.Nonempty := ⟨printedCost37327 n (n - 2), n - 2, by omega, le_rfl, rfl⟩
  have hmin : optimizedCost37327 n ∈ costs := Nat.sInf_mem hc
  let opts := {k : ℕ | 2 ≤ k ∧ k ≤ n - 2 ∧ printedCost37327 n k = optimizedCost37327 n}
  have ho : opts.Nonempty := hmin
  have hm : leastOptimizer37327 n ∈ opts := Nat.sInf_mem ho
  let k := leastOptimizer37327 n
  change 2 ≤ k ∧ k ≤ n - 2 ∧ printedCost37327 n k = optimizedCost37327 n at hm
  have hopt : optimizedCost37327 n ≤ n ^ 2 + 2 := by
    rw [← cost_at_top hn]
    exact Nat.sInf_le (s := costs) ⟨n - 2, by omega, le_rfl, rfl⟩
  have hcost : printedCost37327 n k ≤ n ^ 2 + 2 := hm.2.2.trans_le hopt
  change n < 4 * k
  by_contra! h
  let l := n - k
  have hsum : l + k = n := by dsimp [l]; omega
  have hl : 3 * k ≤ l := by dsimp [l]; omega
  have hkr : 2 ≤ (k : ℝ) := by exact_mod_cast hm.1
  have hlr : 3 * (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hdiv : 1 ≤ (l : ℝ) / (3 * (k : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_right (remainder_bounds hkr) (Nat.cast_nonneg l)
  change ((k : ℝ) + 1 / (3 * (k : ℝ))) * l ≤ stripRatio37327 k * l at hmul
  have hfloor : k * l + 1 ≤ ⌊stripRatio37327 k * l⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [add_mul, one_div, inv_mul_eq_div] at hmul
    linarith
  change l ^ 2 + k ^ 2 + 2 * (⌊stripRatio37327 k * l⌋₊ + 1) ≤ n ^ 2 + 2 at hcost
  have he : n ^ 2 = l ^ 2 + k ^ 2 + 2 * (k * l) := by rw [← hsum]; ring
  omega

open Filter Topology in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hsmall := h.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  let n := max N 128
  have hn : 128 ≤ n := le_max_right _ _
  have hlt := hN n (le_max_left _ _)
  have hk := optimizer_large (n := n) (by omega)
  let k := leastOptimizer37327 n
  change n < 4 * k at hk
  have hkr : (32 : ℝ) ≤ k := by exact_mod_cast (show 32 ≤ k by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkn : (n : ℝ) < 4 * (k : ℝ) := by exact_mod_cast hk
  have hsq : (2 * (n : ℝ)) ^ 2 ≤ 2 * (k : ℝ) ^ 3 := by
    have h1 : (2 * (n : ℝ)) ^ 2 ≤ (8 * (k : ℝ)) ^ 2 := by exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 := mul_nonneg (sq_nonneg (k : ℝ)) (show 0 ≤ 2 * (k : ℝ) - 64 by linarith)
    linarith only [h1, h2, show (8 * (k : ℝ)) ^ 2 = 64 * (k : ℝ) ^ 2 by ring]
  have hroot : 2 * (n : ℝ) ≤ Real.sqrt (2 * (k : ℝ) ^ 3) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
  exact (not_lt_of_ge ((le_div_iff₀ hnr).mpr hroot)) hlt
