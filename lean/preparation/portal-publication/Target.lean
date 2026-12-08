import Mathlib

open scoped BigOperators

abbrev FiveNodeThreeCycles.Positions (L : ℕ) := Fin 3 × Fin L

/-- The common base-order shift cancels in the predecessor minus successor label. -/
def FiveNodeThreeCycles.cycleWeight {L : ℕ} [NeZero L]
    (offset : FiveNodeThreeCycles.Positions L → ℤ)
    (x : FiveNodeThreeCycles.Positions L) : ℤ :=
  offset (x.1, x.2 - 1) - offset (x.1, x.2 + 1)

/-- Each distinct nonzero magnitude is the label of an attachment vertex. -/
def FiveNodeThreeCycles.attachmentLabels {L : ℕ} [NeZero L]
    (offset : FiveNodeThreeCycles.Positions L → ℤ) : Finset ℤ :=
  (Finset.univ.image fun x => |FiveNodeThreeCycles.cycleWeight offset x|).erase 0

/-- Sum the actual ornament labels of the vertices of signed internal weight a. -/
def FiveNodeThreeCycles.labelSum {L : ℕ} [NeZero L] (n : ℕ)
    (offset : FiveNodeThreeCycles.Positions L → ℤ) (a : ℤ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x => FiveNodeThreeCycles.cycleWeight offset x = a),
    ((n : ℤ) + offset x)

/-- Common lengths at which three consistently directed disjoint cycles form
a five-node ornament for some consecutively DDM-labeled base of order n. -/
def FiveNodeThreeCycles.feasibleLengths : Set ℕ :=
  {L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (n : ℕ) (offset : FiveNodeThreeCycles.Positions L → ℤ),
      Set.BijOn offset Set.univ
        (Set.Icc (1 : ℤ) (Fintype.card (FiveNodeThreeCycles.Positions L) : ℤ)) ∧
      (FiveNodeThreeCycles.attachmentLabels offset).card = 5 ∧
      ∀ a ∈ FiveNodeThreeCycles.attachmentLabels offset,
        a ≤ (n : ℤ) ∧
          FiveNodeThreeCycles.labelSum n offset a =
            FiveNodeThreeCycles.labelSum n offset (-a)}

/-- Length seven is attained and every feasible common length is at least seven. -/
def wishpool_target_prop : Prop :=
  IsLeast FiveNodeThreeCycles.feasibleLengths 7
