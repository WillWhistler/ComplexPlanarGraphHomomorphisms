module

public import SymPlGH.Problem.BlackFace.BlackFaceSignedSpokePlane
public import SymPlGH.Problem.BlackFace.BlackFaceSiteAtomOrder

/-!
# Old edge directions and signed ranks

Both ends of an old edge have its original occurrence index. The
signed rank is the position of that exact index in the computed
negative roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

variable (input : PlaneInput)

abbrev BlackFaceSignedEdgeRank.map := publicBlockFaceMap input
open BlackFaceSignedEdgeRank

/-- Read the original edge index and its site-side direction. -/
def publicOldDartChart : Fin input.val.edges.length × Bool ≃ Fin (map input).dartCount where
  toFun p := publicBlockEdgeDart input p.1 p.2
  invFun d := (publicBlockFaceEdge input d,decide (d.val % 2 = 1))
  left_inv := by
    rintro ⟨e,side⟩
    apply Prod.ext
    · exact publicBlockFaceEdge_edgeDart input e side
    · change decide ((publicBlockEdgeDart input e side).val % 2 = 1) = side
      cases side <;> simp
  right_inv := by
    intro d
    apply Fin.ext
    rw [publicBlockEdgeDart_val]
    change 2*(d.val/2)+(decide (d.val % 2 = 1)).toNat = d.val
    by_cases odd : d.val % 2 = 1
    · simp only [odd,decide_true,Bool.toNat_true]
      omega
    · simp only [odd,decide_false,Bool.toNat_false,add_zero]
      omega

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

/-- The negative edges of the public input. -/
abbrev PublicNegativeEdge := {e : Fin input.val.edges.length // computedPublicNegativeEdge input success e = true}

/-- The compact signed roster used by the public shape writer. -/
abbrev publicNegativeRoster := numberedCheckerboardNegativeRosterProgram.run (numericCheckerboardTables (map input))

/-- The numerical signed rank and the actual old negative edge
are equivalent, even in the presence of parallel edges. -/
def publicNegativeEdgeRank : PublicNegativeEdge input success ≃ Fin (publicNegativeRoster input).length := by
  let roster := publicNegativeRoster input
  have present (e : PublicNegativeEdge input success) : e.val.val ∈ roster :=
    (mem_numberedCheckerboardNegativeRoster_exact input success e.val.val).mpr ⟨e.val,rfl,e.property⟩
  let rank : PublicNegativeEdge input success → Fin roster.length :=
    fun e => ⟨roster.idxOf e.val.val,List.idxOf_lt_length_iff.mpr (present e)⟩
  exact Equiv.ofBijective rank ⟨by
    intro e f same
    apply Subtype.ext
    apply Fin.ext
    simpa only [rank,List.idxOf_get] using congrArg roster.get same, by
    intro i
    obtain ⟨e,atIndex,negative⟩ := (mem_numberedCheckerboardNegativeRoster_exact input success (roster.get i)).mp
      (List.get_mem roster i)
    refine ⟨⟨e,negative⟩,Fin.ext ?_⟩
    change roster.idxOf e.val = i.val
    rw [atIndex]
    exact List.get_idxOf (numberedCheckerboardNegativeRoster_nodup (map input)) i⟩

/-- The rank of a negative edge is its position in the negative roster. -/
@[simp] theorem publicNegativeEdgeRank_val (e : PublicNegativeEdge input success) :
    (publicNegativeEdgeRank input success e).val = (publicNegativeRoster input).idxOf e.val.val := rfl

end SymPlGH.Record
