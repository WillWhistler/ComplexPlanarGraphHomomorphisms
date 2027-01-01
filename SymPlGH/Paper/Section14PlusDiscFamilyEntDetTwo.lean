module

public import SymPlGH.Paper.Section14PlusDiscEntInv
public import SymPlGH.Paper.Section14PlusDetachedEqDup

/-! # The closing equality of a detached tree has only colour letters -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)}
  {i j o iT vbT : ℕ} {s : Bool} {two : CExpr P.R.signature} {l : H}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐈" => inPC T P.X 𝐖
local notation "𝐎" => outPC T P.X 𝐖
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐋𝐯" => leavesFrom (Record.plusD Cat K r) 0

private theorem detTwo_occ {k : Fin P.R.signature.coupons}
    (hk : Cat.eqTwo s = some k) (he : (o, CExpr.occ k) ∈ 𝐋𝐯)
    (x : ℕ × ℕ) (hx : x ∈ leafRunLetters 𝐖 (.occ k) o) :
    colAt Cat r.program 𝐋𝐯 x = true := by
  obtain ⟨hi, ho⟩ := Cat.eqTwo_words s k hk
  have hc : colF Cat (P.X.letterOf (Cat.colour s)) = true := colF_colourLetter s false
  have hd : colF Cat (P.X.letterOf ((Cat.colour s).1, !(Cat.colour s).2)) = true :=
    colF_colourLetter s true
  simp only [leafRunLetters, runSrc, runTgt, lettersAt, hi, ho] at hx
  change x ∈ [(o,0), (o,1)] at hx
  simp at hx
  rcases hx with rfl | rfl <;>
    rw [colAt_of_leaf (leavesFrom_nodup _ 0) he] <;> simp [leafLetterF, hi, ho, hc, hd]

private theorem detTwo_colour
    (htwo : Cat.occAt r.program rleg i j (Cat.eqTwo s)
      [Cat.colourLetter s true, Cat.colourLetter s false] [] = some two)
    (hp : PosAt (Record.plusD Cat K r) two o iT vbT) :
    ∀ e ∈ leavesFrom two o, ∀ x ∈ leafRunLetters 𝐖 e.2 e.1, colAt Cat r.program 𝐋𝐯 x = true := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff, PlusCatalogue.wrapOcc] at htwo
  obtain ⟨k, hk, rfl⟩ := htwo
  intro e he x hx
  have he' := leavesFrom_posAt hp _ he
  simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append, List.mem_singleton] at he
  rcases he with (he | he | rfl) | rfl | rfl
  · rw [(leavesFrom_leaf (isLeaf_stdLegSD _ _ _ _ _ _) _).1, List.mem_singleton] at he
    subst e
    exact colAt_colourLeg he' hx
  · rw [(leavesFrom_leaf (isLeaf_stdLegSD _ _ _ _ _ _) _).1, List.mem_singleton] at he
    subst e
    exact colAt_colourLeg he' hx
  · simp [leafRunLetters, runSrc, runTgt, lettersAt, word_emptyPort] at hx
  · exact detTwo_occ hk he' x hx
  · simp [leafRunLetters, runSrc, runTgt, lettersAt, word_emptyPort] at hx

/-- Neither of the two input legs nor the equality coupon has a letter in U. -/
theorem Record.entSim_detTwo
    (hU : ∀ x, U x → colAt Cat r.program 𝐋𝐯 x = false)
    (htwo : Cat.occAt r.program rleg i j (Cat.eqTwo s)
      [Cat.colourLetter s true, Cat.colourLetter s false] [] = some two)
    (hp : PosAt (Record.plusD Cat K r) two o iT vbT) :
    Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr two o l := by
  rintro x a hu ⟨e,he,k,hk⟩
  have hm : (e.1,e.2.1) ∈ leavesFrom two o := by
    rw [leavesFrom_eq_leafInfo (outP := 𝐎) l]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have hx : x ∈ leafRunLetters 𝐖 e.2.1 e.1 := by
    rcases hk with ⟨hy,-⟩ | ⟨hy,-⟩
    · obtain ⟨y,hy',rfl⟩ := Option.map_eq_some_iff.mp hy
      exact List.mem_map.mpr ⟨y,List.mem_append_left _ (List.mem_of_getElem? hy'),rfl⟩
    · obtain ⟨y,hy',rfl⟩ := Option.map_eq_some_iff.mp hy
      exact List.mem_map.mpr ⟨y,List.mem_append_right _ (List.mem_of_getElem? hy'),rfl⟩
  exact Bool.noConfusion ((hU x hu).symm.trans (detTwo_colour htwo hp _ hm x hx))


end SymPlGH.Paper.Section14Record
