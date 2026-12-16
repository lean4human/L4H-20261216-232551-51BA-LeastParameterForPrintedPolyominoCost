import Mathlib

open Filter Topology

noncomputable def stripRatio37327 (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * ((k : ℝ)^2 - 1) / ((k : ℝ)^2 + k - Real.sqrt (2 * (k : ℝ) + 2))

noncomputable def printedCost37327 (n k : ℕ) : ℕ :=
  (n - k)^2 + k^2 + 2 * (⌊stripRatio37327 k * (n - k : ℕ)⌋₊ + 1)

noncomputable def optimizedCost37327 (n : ℕ) : ℕ :=
  sInf {u : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 2 ∧ printedCost37327 n k = u}

noncomputable def leastOptimizer37327 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ k ≤ n - 2 ∧ printedCost37327 n k = optimizedCost37327 n}

def wishpool_target_prop : Prop :=
  Tendsto (fun n : ℕ => Real.sqrt (2 * (leastOptimizer37327 n : ℝ)^3) / n) atTop (𝓝 1)
