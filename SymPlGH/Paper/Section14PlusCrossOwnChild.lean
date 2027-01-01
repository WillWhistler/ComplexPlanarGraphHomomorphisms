module

public import SymPlGH.Paper.Section14PlusCrossEntryIH
public import SymPlGH.Paper.Section14PlusWrapOwnChild

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐅" => bandTLift Cat K r T
local notation "𝐓" => Record.plusD Cat K r

local notation "𝐀" => Section14Composite.Piece P
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))

/-- Both parts of a node carry the lifts of their entries with nonempty word. -/
def CrossEntryPartsLift (N : NodeParts P) (E : List GeomEntry × List GeomEntry) (l : H) : Prop :=
  (∀ Δ, N.disc = some Δ → Record.CrossEntryLift Cat K r T (Δ.term 𝐊) E.1 l) ∧
  (∀ b, N.body = some b → Record.CrossEntryLift Cat K r T (b.term 𝐊) E.2 l)

variable {Cat K r T} in
theorem Record.CrossEntryLift.disc {Δ : Disc Letter 𝐀} {es : List GeomEntry} {l : H}
    (hd : Record.CrossEntryLift Cat K r T (Δ.term 𝐊) es l) :
    Record.CrossEntryLift Cat K r T ((Body.disc Δ .nil).term 𝐊) (prefE [Step.tens_l] es) l := by
  intro e he hne
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  have h₀ : 𝐨 (.ident []) = 1 := (ins_id_empty Cat r.program T).2
  change bandTLift Cat K r T (bandKeyStart Cat K r u.2.2).1 (bandKeyStart Cat K r u.2.2).2
    (tLift 𝐨 (Δ.term 𝐊) u.1 (permLift (𝐨 (.ident [])) l))
  rw [h₀, permLift, inv_one, one_mul]
  exact hd u hu hne

variable {Cat K r T} in
theorem CrossEntryPartsLift.discParts {Δ : Disc Letter 𝐀} {es : List GeomEntry} {l : H}
    (hd : Record.CrossEntryLift Cat K r T (Δ.term 𝐊) es l) :
    CrossEntryPartsLift Cat K r T (Section14Composite.discParts Δ) (es, prefE [Step.tens_l] es) l := by
  constructor
  · intro d he
    obtain rfl := Option.some.inj he
    exact hd
  · intro b he
    obtain rfl := Option.some.inj he
    exact hd.disc

/-- The common induction step for the child of a node. The right lift in the
induction hypothesis is read directly along the same path as the leaf offset. -/
theorem Record.CrossEntryAt.child {i o a : ℕ} {E : ENode} {p : List Step}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some E) (hch : WrapChild E a p)
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → Record.CrossEntryAt Cat K r leg cands T j u)
    {iT vbT : ℕ} {l : H} (hp : PosAtL 𝐎 1 𝐓 (Record.xAt Cat K r i) o iT vbT l) :
    a < i ∧ WrapNodeAt Cat K r a (Record.childOff Cat K r i p o) ∧
    CrossEntryPartsLift Cat K r T (Record.partsAt' Cat leg cands K r a)
      (Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o))
      (wireLift 𝐎 (Record.xAt Cat K r i) p l) := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he hch
  obtain ⟨i', hp'⟩ := hp.rot_subAt (Record.bandChild_sub Cat K r hw he hch)
  exact ⟨ha, hwa, ih a ha _ hwa i' _ _ hp'⟩


end SymPlGH.Paper.Section14Record
