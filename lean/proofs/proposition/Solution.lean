-- trureturing-ref: 72152639285555bc8a78c8eeb4d38e0121709e1b
import Target
import D5.S1.Words.Complexity.ThueMorseReducedAbelianRecurrence

open D5.S1.Words.Complexity

private theorem ThueMorse.complexity_eq (length : Nat) :
    (Set.range (fun start => parikh (runCompress (factor length start)))).ncard =
      R length := by
  classical
  have hRange : Set.range (fun start => parikh (runCompress (factor length start))) =
      (↑(reducedAbelianClasses length) : Set (Nat × Nat)) := by
    ext pair
    rw [Set.mem_range, Finset.mem_coe, reducedAbelianClasses, Finset.mem_filter]
    constructor
    · rintro ⟨start, rfl⟩
      have hLength : (runCompress (factor length start)).length ≤ length := by
        simpa [factor, runCompress] using
          (List.destutter_sublist (fun a b => a ≠ b) (factor length start)).length_le
      refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, start,
        reducedParikh_eq_parikh_runCompress length start⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (List.count_le_length.trans hLength))
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (List.count_le_length.trans hLength))
    · rintro ⟨_, start, hStart⟩
      exact ⟨start, (reducedParikh_eq_parikh_runCompress length start).symm.trans hStart⟩
  rw [hRange, Set.ncard_coe_finset, R]

private theorem ThueMorse.complexity_unbounded (bound : Nat) :
    ∃ length, 2 ≤ length ∧ bound < R length := by
  induction bound with
  | zero => exact ⟨2, by decide, by rw [reducedAbelianComplexity_two]; decide⟩
  | succ bound ih =>
    obtain ⟨length, hLength, hBound⟩ := ih
    let n := length - 1
    have hn : n ≠ 0 := by dsimp [n]; omega
    have hPrev : n + 1 = length := by dsimp [n]; omega
    have hRec := (reducedAbelianComplexity_even_recurrence_and_signed_difference n).1
    simp only [ite_eq_right hn, hPrev] at hRec
    exact ⟨4 * n, by omega, by omega⟩

private theorem ThueMorse.exists_digits (base : Nat) (hBase : 2 ≤ base) (n : Nat)
    (hPos : 0 < n) :
    ∃ (first : Fin base) (rest : List (Fin base)), 0 < first.val ∧
      rest.foldl (fun value digit => value * base + digit.val) first.val = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hSmall : n < base
    · exact ⟨⟨n, hSmall⟩, [], hPos, rfl⟩
    have hQuotientLt : n / base < n := Nat.div_lt_self hPos (by omega)
    have hQuotientPos : 0 < n / base := Nat.div_pos (by omega) (by omega)
    obtain ⟨first, rest, hFirst, hValue⟩ := ih (n / base) hQuotientLt hQuotientPos
    let last : Fin base := ⟨n % base, Nat.mod_lt n (by omega)⟩
    refine ⟨first, rest ++ [last], hFirst, ?_⟩
    rw [List.foldl_append, hValue]
    change n / base * base + n % base = n
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ base : Nat, 2 ≤ base →
    ¬ ∃ (stateCount : Nat) (initial : Fin stateCount)
        (step : Fin stateCount → Fin base → Fin stateCount)
        (output : Fin stateCount → Nat),
      ∀ length : Nat, 0 < length →
        ∀ (first : Fin base) (rest : List (Fin base)),
          0 < first.val →
          rest.foldl (fun value digit => value * base + digit.val) first.val = length →
          output (rest.foldl step (step initial first)) =
            (Set.range (fun start => parikh (runCompress (factor length start)))).ncard
  rintro base hBase ⟨stateCount, initial, step, output, hOutput⟩
  let bound := Finset.univ.sup output
  obtain ⟨length, hLength, hUnbounded⟩ := ThueMorse.complexity_unbounded bound
  obtain ⟨first, rest, hFirst, hValue⟩ := ThueMorse.exists_digits base hBase length (by omega)
  have hCompute := hOutput length (by omega) first rest hFirst hValue
  rw [ThueMorse.complexity_eq] at hCompute
  have hBound : output (rest.foldl step (step initial first)) ≤ bound :=
    Finset.le_sup (Finset.mem_univ _)
  omega
