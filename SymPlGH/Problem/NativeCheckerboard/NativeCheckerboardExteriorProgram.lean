module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteExteriorNumbers
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Print the exterior addresses of the local site writer

A unary arm count gives one block per arm. The signed address
is followed by its two face rails. Internal work and feed addresses
do not occur in the exterior word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece

abbrev N_nativeCheckerboardExteriorProgram := natBitEncoding
abbrev U_nativeCheckerboardExteriorProgram := unaryNatBitEncoding
abbrev S_nativeCheckerboardExteriorProgram := templateSocketBits
abbrev Sockets_nativeCheckerboardExteriorProgram := listBitEncoding S_nativeCheckerboardExteriorProgram
abbrev Pair_nativeCheckerboardExteriorProgram := prodBitEncoding N_nativeCheckerboardExteriorProgram N_nativeCheckerboardExteriorProgram

def NativeCheckerboardExteriorProgram.armBlock (side : Bool) (n i : ℕ) : List TemplateSocket :=
  let base := if side then 0 else 1+(n+1)
  [(side,i+1),(false,base+(i+i)),(false,base+(i+i)+1)]
open NativeCheckerboardExteriorProgram

def armBlockProgram (side : Bool) : Program (ℕ × ℕ) (List TemplateSocket) Pair_nativeCheckerboardExteriorProgram Sockets_nativeCheckerboardExteriorProgram :=
  let n := projectFirst N_nativeCheckerboardExteriorProgram N_nativeCheckerboardExteriorProgram
  let i := projectSecond N_nativeCheckerboardExteriorProgram N_nativeCheckerboardExteriorProgram
  let one := constant Pair_nativeCheckerboardExteriorProgram N_nativeCheckerboardExteriorProgram 1
  let beyondRoot := add.comp (one.fanout (add.comp (n.fanout one)))
  let base := if side then constant Pair_nativeCheckerboardExteriorProgram N_nativeCheckerboardExteriorProgram 0 else beyondRoot
  let firstFace := add.comp (base.fanout (add.comp (i.fanout i)))
  let addr (b : Bool) (j : Program (ℕ × ℕ) ℕ Pair_nativeCheckerboardExteriorProgram N_nativeCheckerboardExteriorProgram) :=
    (constant Pair_nativeCheckerboardExteriorProgram boolBitEncoding b).fanout j
  listFixedPrograms Pair_nativeCheckerboardExteriorProgram S_nativeCheckerboardExteriorProgram [addr side (add.comp (i.fanout one)),addr false firstFace,
    addr false (add.comp (firstFace.fanout one))]

private theorem armBlockProgram_run (side : Bool) (n i : ℕ) :
    (armBlockProgram side).run (n,i) = armBlock side n i := by
  cases side <;> simp [armBlockProgram,armBlock]

/-- Print all local exterior addresses in the original physical order. -/
def siteExteriorProgram (side : Bool) : Program ℕ (List TemplateSocket) U_nativeCheckerboardExteriorProgram Sockets_nativeCheckerboardExteriorProgram :=
  let blocks := (retainedWordRow (armBlockProgram side)).comp
    (unaryToBinary.fanout (unaryRange.comp successorUnary))
  (flattenFramedList S_nativeCheckerboardExteriorProgram).comp blocks

/-- Running `siteExteriorProgram` on `n` returns `((List.range (n+1)).map (armBlock side
    n)).flatten`. -/
theorem siteExteriorProgram_run (side : Bool) (n : ℕ) :
    (siteExteriorProgram side).run n = ((List.range (n+1)).map (armBlock side n)).flatten := by
  simp only [siteExteriorProgram,Program.comp_run,Program.fanout_run,unaryToBinary_run,unaryRange_run,
    successorUnary_run,retainedWordRow_run,flattenFramedList_run]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  exact armBlockProgram_run side n i

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- The site exterior program lists the local socket numbers of the exterior vertices of the
    checkerboard site layout after the root. -/
theorem siteExteriorProgram_layout (n : ℕ) :
    (siteExteriorProgram side).run n =
      List.ofFn (fun i : Fin (checkerboardSiteArity n) =>
        localSocketNumber (layoutExterior D n (Fin.natAdd 1 i))) := by
  rw [siteExteriorProgram_run,← List.map_coe_finRange_eq_range,List.map_map,← List.ofFn_eq_map]
  let slot := fun i : Fin (checkerboardSiteArity n) => localSocketNumber (layoutExterior D n (Fin.natAdd 1 i))
  have many : checkerboardSiteArity n = (n+1)*3 := (checkerboardSiteArity_eq n).trans (Nat.mul_comm _ _)
  change _ = List.ofFn slot
  rw [List.ofFn_congr many,List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext arm
  have address (j : Fin 3) {bound : arm.val*3+j.val < (n+1)*3} :
      Fin.cast many.symm ⟨arm.val*3+j.val,bound⟩ = checkerboardSiteTripleIndex n (arm,j) := by
    apply Fin.ext
    simp only [Fin.val_cast,checkerboardSiteTripleIndex_val]
    omega
  simp only [Function.comp_apply,address]
  change armBlock side n arm.val =
    List.ofFn (slot ∘ fun i => checkerboardSiteTripleIndex n (arm,i))
  have signed := layoutExterior_signed D n arm
  have face0 := layoutExterior_face D n arm 0
  have face1 := layoutExterior_face D n arm 1
  change [_ ,_,_] = [slot (checkerboardSiteTripleIndex n (arm,0)),
    slot (checkerboardSiteTripleIndex n (arm,(0 : Fin 2).succ)),
    slot (checkerboardSiteTripleIndex n (arm,(1 : Fin 2).succ))]
  change _ = [localSocketNumber (layoutExterior D n (Fin.natAdd 1 (checkerboardSiteTripleIndex n (arm,0)))),
    localSocketNumber (layoutExterior D n (Fin.natAdd 1 (checkerboardSiteTripleIndex n (arm,(0 : Fin 2).succ)))),
    localSocketNumber (layoutExterior D n (Fin.natAdd 1 (checkerboardSiteTripleIndex n (arm,(1 : Fin 2).succ))))]
  rw [signed,face0,face1]
  simp only [Fin.val_zero,Fin.val_one,add_zero]

end SymPlGH.Record.CheckerboardSiteCoupon
