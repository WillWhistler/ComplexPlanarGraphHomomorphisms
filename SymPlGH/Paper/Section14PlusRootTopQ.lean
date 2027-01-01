module

public import SymPlGH.Paper.Section14PlusTableFinalC4
public import SymPlGH.Paper.Section14PlusKeyTopAt
public import SymPlGH.Paper.Section14PlusDiscSeamRows
public import SymPlGH.Paper.Section14PlusDiscFamilyRowAll
public import SymPlGH.Paper.Section14PlusDiscFamilyRowZero
public import SymPlGH.Paper.Section14PlusFoldEnvRoot

/-!
# The top label of the gate from the code of the root (proof of Lemma 14.36)

At a tuple naming labels, the top label of the root key of the data of the root is `1` exactly when the top part of
a code is `1`, for every code whose top part is the top label of the key at the position of the root in the list of
the discs with seams (`plusRoot_htop_of_keyTop`): that member of the list is the root disc at the base point
(`plusDiscList_rootPos`), and the top label of a key at a tuple naming labels is read at the data of the root
(`plusKeyTopAt_of_names`). This is the field `htop` of the fold with the root gate at the test `topC k :=
plusFoldTop k = 1`, from the top part of the code of the root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The untyped datum of the expansion. -/
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The station of the root. -/
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) :
    Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)

variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) → PlusDiscKey X →
    t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (S : Section14Concrete X Cp) (cands : Bool → List Letter)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

/-- **A test of the top label at a closed text is a test of a label of the group at a key**, at a closed text. -/
theorem plusTextTopOf_iff_permOf {κ : Type} (k : κ)
    (G₁ : (r : Record) → (t : PlusClosedText X Cp r) → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Prop)
    (G₂ : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) →
      (𝐓𝐃).Perms)
    (h : ∀ r t ℓ, G₁ r t ℓ ↔ G₂ r t k ℓ = 1) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (ℓ : PlusTextLabels X o), o.isSome →
      (plusTextTopOf X G₁ o ℓ ↔ plusTextPermOf X G₂ o k ℓ = 1)
  | some ⟨r, t⟩, ℓ, _ => h r t ℓ

/-- **The member of the list of the discs with seams at the position of the root is the root disc at the base point.** -/
theorem plusRunList'_getD_rootPos (x : Input D) (dk : PlusDiscKey X) :
    (plusRunList' X S cands x).getD (plusRootPos (plusRunDisc' X S cands x) (plusRunLeaf X)
      (plusRunStations' X S cands x) 𝛚₀) dk = (plusRunDisc' X S cands x, [], 𝛚₀) := by
  have hmem : 𝛚₀ ∈ plusRunStations' X S cands x (plusRunDisc' X S cands x) [] := by
    rw [plusRunStations'_root]
    exact plusRunStations_base X
  unfold plusRunList'
  rw [List.getD_eq_getElem _ _ (plusRootPos_lt _ _ _ hmem)]
  exact plusDiscList_rootPos _ _ _ hmem

set_option maxHeartbeats 4000000 in
/-- **The field `htop` of the fold with the root gate from the top part of the code of the root** (Lemma 14.36): at a
tuple naming labels, for every code whose top part is the top label of the key at the position of the root in the
list of the discs with seams, the top label of the root key of the data of the root is `1` exactly when the top part
of the code is `1`. -/
theorem plusRoot_htop_of_keyTop {r' : ℕ}
    (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)
    (x : Input D) (z : Fin (plusFoldArity X S x) → Fin (𝐓𝐃).slotWidth) {ℓ : PlusTextLabels X (plusFoldText X S x)}
    (hn : plusFoldNames X S x z = some ℓ) (dk : PlusDiscKey X) (k : Fin r')
    (hQ : plusFoldTop X k = plusKeyTopAt X frZ dfl S rd x ((plusRunList' X S cands x).getD
      (plusRootPos (plusRunDisc' X S cands x) (plusRunLeaf X) (plusRunStations' X S cands x) 𝛚₀) dk) z
      (words := words)) :
    plusTextTopOf X (plusRootReadTop X frZ dfl rd (fun x => ((plusRunDisc' X S cands x, [], 𝛚₀) : PlusDiscKey X)) x
      (words := words)) (plusFoldText X S x) ℓ ↔ plusFoldTop X k = 1 := by
  rw [hQ, plusRunList'_getD_rootPos X S cands x dk, plusKeyTopAt_of_names X frZ dfl S rd x _ z hn]
  refine plusTextTopOf_iff_permOf X ((plusRunDisc' X S cands x, [], 𝛚₀) : PlusDiscKey X)
    (plusRootReadTop X frZ dfl rd (fun x => ((plusRunDisc' X S cands x, [], 𝛚₀) : PlusDiscKey X)) x (words := words))
    (fun r t k ℓ => plusRootTopOn X frZ dfl r (rd x r t).tD k ((rd x r t).relabel ℓ) (words := words))
    (fun _ _ _ => Iff.rfl) _ ℓ ?_
  cases ho : plusFoldText X S x with
  | none =>
      have h0 := plusFoldNames_none X S ho z
      rw [hn] at h0
      exact absurd h0 (by simp)
  | some _ => rfl

end SymPlGH.Paper.Section14Record
