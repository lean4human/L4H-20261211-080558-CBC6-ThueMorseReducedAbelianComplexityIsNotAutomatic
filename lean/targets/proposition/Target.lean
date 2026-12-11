import Mathlib

def wishpool_target_prop : Prop :=
  let letter : Nat → Bool :=
    Nat.binaryRec false fun bit _ parity => bit != parity
  let reducedParikh : Nat → Nat → Nat × Nat := fun length start =>
    let factor := (List.range length).map (fun offset => letter (start + offset))
    let reduced := factor.destutter (fun a b => a ≠ b)
    (reduced.count false, reduced.count true)
  let complexity : Nat → Nat := fun length =>
    (Set.range (reducedParikh length)).ncard
  ∀ base : Nat, 2 ≤ base →
    ¬ ∃ (stateCount : Nat) (initial : Fin stateCount)
        (step : Fin stateCount → Fin base → Fin stateCount)
        (output : Fin stateCount → Nat),
      ∀ length : Nat, 0 < length →
        ∀ (first : Fin base) (rest : List (Fin base)),
          0 < first.val →
          rest.foldl (fun value digit => value * base + digit.val) first.val = length →
          output (rest.foldl step (step initial first)) = complexity length
