module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsSeq
public import SymPlGH.Paper.Section14PlusDiscNodeSimSeg
public import SymPlGH.Paper.Section14PlusNarrowRun
public import SymPlGH.Paper.Section14DiscAtomShapes

/-! # Reading the preserved source moves and top label at changed variable offsets -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
    (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
    (X : CompressedExpansion R₀.signature) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐢" => inPC T X ws
local notation "𝐨" => outPC T X ws
local notation "𝐭" => topCL code act 𝐢 𝐨
local notation "𝐬" => srcMoves T code act 𝐢 𝐨 X ws

variable {T code act X ws} {f g r s : CExpr R₀.signature}
local notation "𝐡" => InsAgree T code act X ws


theorem InsAgree.src_seg (h : 𝐡 f g) (l : H) {vb vb' : ℕ} {y y' : List (Fin d)}
    (he : (y.drop vb).take (nVars f) = (y'.drop vb').take (nVars g))
    {j : ℕ} (hj : j < inLen ws f) :
    movesPerm (𝐬 l f vb y j) = movesPerm (𝐬 l g vb' y' j) := by
  rw [h.src l vb y j hj]
  rw [h.nv] at he
  rw [srcMoves_seg T code act 𝐢 𝐨 X ws g l vb vb' y y' j he]

theorem InsAgree.top_seg (h : 𝐡 f g) (l : H) {vb vb' : ℕ} {y y' : List (Fin d)}
    (he : (y.drop vb).take (nVars f) = (y'.drop vb').take (nVars g)) :
    𝐭 f ((y.drop vb).take (nVars f)) l = 𝐭 g ((y'.drop vb').take (nVars g)) l := by
  rw [h.top (y.drop vb) l]
  rw [h.nv] at he
  rw [he]

variable {P : PlusData} {Cat : PlusCatalogue P} {t u : Term Letter (Section14Composite.Piece P)}

theorem BendsListed.of_shapes (ht : Section14Composite.AtomShapes Cat ws t) :
    BendsListed Cat t :=
  BendsListed.of_targets Cat (fun a ha => ((atomShapes_iff Cat ws t).mp ht |>.1 a ha).2.2.2)

theorem BendsListed.sub (hb : BendsListed Cat t) {p : List Step} (hp : t.sub p = some u) :
    BendsListed Cat u := fun a ha => hb a (Term.sub_parts t p u hp a ha)

theorem BendsListed.at_sub (ht : Section14Composite.AtomShapes Cat ws t) {p : List Step} (hp : t.sub p = some u) :
    BendsListed Cat u := (BendsListed.of_shapes ht).sub hp

end SymPlGH.Paper.Section14Record
