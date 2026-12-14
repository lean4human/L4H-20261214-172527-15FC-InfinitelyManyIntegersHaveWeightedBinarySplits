import Target

open scoped BigOperators

-- Borwein and Loring, Mathematics of Computation 54 (1990), p. 382, Proposition 1.
-- The telescope below proves their finite sum formula directly over ℚ.
-- Earlier Lean formalization by Linmiao Xu in linrock/math-proofs (Apache-2.0).
-- https://github.com/linrock/math-proofs/blob/b53791ff6294b4b90e3653970367f127a52fd16e/erdos-261/Proofs/Definitions261.lean

private def E261.weight (n : ℕ) : ℚ := (n : ℚ) / (2 : ℚ) ^ n

private def E261.tail (n : ℕ) : ℚ := ((n : ℚ) + 2) / (2 : ℚ) ^ n

private theorem E261.weight_succ (n : ℕ) :
    E261.weight (n + 1) = E261.tail n - E261.tail (n + 1) := by
  have hden : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [E261.weight, E261.tail, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hden] <;> ring

private theorem E261.sum_block (n t : ℕ) :
    (∑ i : Fin t, E261.weight (n + i.val + 1)) = E261.tail n - E261.tail (n + t) := by
  induction t with
  | zero => simp only [Fin.sum_univ_zero, Nat.add_zero, sub_self]
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, E261.weight_succ (n + t)]
    change E261.tail n - E261.tail (n + t) +
      (E261.tail (n + t) - E261.tail (n + t + 1)) = E261.tail n - E261.tail (n + t + 1)
    ring

private theorem E261.split_of_power (n t : ℕ) (ht : 2 ≤ t)
    (hpower : n + t + 2 = 2 ^ (t + 1)) : erdos261FiniteSplit n := by
  refine ⟨t, ht, (fun i : Fin t => n + i.val + 1), ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    change n + i.val + 1 = n + j.val + 1 at hij
    omega
  · intro i
    change 1 ≤ n + i.val + 1
    omega
  · change E261.weight n = ∑ i : Fin t, E261.weight (n + i.val + 1)
    rw [E261.sum_block]
    have hcast : ((n + t : ℕ) : ℚ) + 2 = (2 : ℚ) ^ (t + 1) := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using
        (congrArg (fun k : ℕ => (k : ℚ)) hpower)
    have hlast : E261.tail (n + t) = 2 / (2 : ℚ) ^ n := by
      rw [E261.tail, hcast, pow_add (2 : ℚ) n t, pow_succ (2 : ℚ) t]
      have hn : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      have hd : (2 : ℚ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hn, hd] <;> ring
    rw [hlast, E261.weight, E261.tail, add_div]
    ring

-- The paper's parameter is M = r + 3, so the block length is r + 2.
private def E261.input (r : ℕ) : ℕ := 2 ^ (r + 3) - (r + 4)

private theorem E261.pow_bound (r : ℕ) : r + 5 ≤ (2 : ℕ) ^ (r + 3) := by
  induction r with
  | zero => decide
  | succ r ih =>
    change r + 1 + 5 ≤ (2 : ℕ) ^ (r + 3 + 1)
    rw [pow_succ]
    omega

private theorem E261.input_add (r : ℕ) : E261.input r + (r + 4) = 2 ^ (r + 3) := by
  have hbound := E261.pow_bound r
  unfold E261.input
  exact Nat.sub_add_cancel (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  change {n : ℕ | 0 < n ∧ erdos261FiniteSplit n}.Infinite
  have hmono : StrictMono E261.input := by
    apply strictMono_nat_of_lt_succ
    intro r
    have hcurrent := E261.input_add r
    have hnext := E261.input_add (r + 1)
    change E261.input (r + 1) + (r + 1 + 4) = 2 ^ (r + 3 + 1) at hnext
    rw [pow_succ] at hnext
    have hbound := E261.pow_bound r
    omega
  refine Set.infinite_of_injective_forall_mem hmono.injective ?_
  intro r
  change 0 < E261.input r ∧ erdos261FiniteSplit (E261.input r)
  have hidentity := E261.input_add r
  have hbound := E261.pow_bound r
  refine ⟨by omega, E261.split_of_power (E261.input r) (r + 2) (by omega) ?_⟩
  change E261.input r + (r + 2) + 2 = 2 ^ (r + 3)
  omega
