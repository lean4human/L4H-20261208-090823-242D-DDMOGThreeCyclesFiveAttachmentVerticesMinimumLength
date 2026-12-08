-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles

open D5.S3.Combinatorics.EdgeLabeling
open DDMOGThreeNodeOrnaments DDMOGFiveNodeFamilies

private theorem feasible_iff_fiveNodeLengths (L : ℕ) :
    L ∈ FiveNodeThreeCycles.feasibleLengths ↔ L ∈ fiveNodeLengths 3 := by
  constructor
  · rintro ⟨hL, n, offset, labels⟩
    let : NeZero L := ⟨by omega⟩
    let G : Digraph (Fin n) := ⊥
    let g (i : Fin n) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : AceskaLortRippergerSparsest14.IsDDMLabeling G g := edgeless_ddm n
    have ho : WeightedSum.CycleLabelAt 5 n offset := labels
    have ho' : WeightedSum.CycleLabelAt 5 (Fintype.card (Fin n)) offset := by
      simpa using ho
    obtain ⟨h, hh⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mp ⟨offset, ho'⟩
    exact ⟨hL, Fin n, inferInstance, G, g, h, hG, hg, hh⟩
  · rintro ⟨hL, V, _, G, g, h, hG, hg, hh⟩
    let : NeZero L := ⟨by omega⟩
    obtain ⟨offset, ho⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, hh⟩
    exact ⟨hL, Fintype.card V, offset, ho⟩

theorem wishpool_solution : wishpool_target_prop := by
  have upstream := DDMOGFiveNodeThreeCycles.threeCycles_fiveNode_minimum
  exact ⟨(feasible_iff_fiveNodeLengths 7).mpr upstream.1,
    fun L hL => upstream.2 ((feasible_iff_fiveNodeLengths L).mp hL)⟩
