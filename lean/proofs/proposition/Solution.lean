import Target

open scoped BigOperators

theorem split15fc_tail (n k : ℕ) :
    ∑ j ∈ Finset.range k, ((n + 1 + j : ℕ) : ℚ) / (2 : ℚ) ^ (n + 1 + j) =
      ((n : ℚ) + 2) / (2 : ℚ) ^ n - ((n : ℚ) + k + 2) / (2 : ℚ) ^ (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : (2 : ℚ) ^ (n + 1 + k) = 2 * (2 : ℚ) ^ (n + k) := by
      rw [show n + 1 + k = (n + k) + 1 by omega, pow_succ]; ring
    have h3 : (2 : ℚ) ^ (n + (k + 1)) = 2 * (2 : ℚ) ^ (n + k) := by
      rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ]; ring
    rw [h2, h3]
    have hp : (2 : ℚ) ^ (n + k) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    field_simp
    ring

theorem split15fc_family (n k : ℕ) (hk : 2 ≤ k) (hsum : n + k + 2 = 2 ^ (k + 1)) :
    erdos261FiniteSplit n := by
  refine ⟨k, hk, fun j => n + 1 + j.val, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (by simpa using hij)
  · intro j
    show 1 ≤ n + 1 + j.val
    omega
  · rw [Fin.sum_univ_eq_sum_range (fun j => ((n + 1 + j : ℕ) : ℚ) / (2 : ℚ) ^ (n + 1 + j)) k,
      split15fc_tail]
    have hq : ((n : ℚ) + k + 2) = (2 : ℚ) ^ (k + 1) := by
      have : ((n + k + 2 : ℕ) : ℚ) = ((2 ^ (k + 1) : ℕ) : ℚ) := by rw [hsum]
      push_cast at this
      linarith
    rw [hq]
    have hp : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show (2 : ℚ) ^ (n + k) = (2 : ℚ) ^ n * (2 : ℚ) ^ k by rw [pow_add],
      show (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k by rw [pow_succ]; ring]
    have hk' : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    ring

theorem split15fc_bound (m : ℕ) : 2 * m + 8 ≤ 2 ^ (m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ]
    omega

theorem wishpool_solution : wishpool_target_prop := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  have hb := split15fc_bound m
  refine ⟨2 ^ (m + 3) - (m + 4), ⟨by omega, split15fc_family _ (m + 2) (by omega) ?_⟩, by omega⟩
  rw [show m + 2 + 1 = m + 3 by omega]
  omega
