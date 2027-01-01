module

public import SymPlGH.Paper.Section14PlusDiscMirrorBank
public import SymPlGH.Paper.Section14CompositeLemmaDiscLeg
public import SymPlGH.Paper.Section14PlusSupportFold
public import SymPlGH.Paper.Section14PlusShapeCodeFold
public import SymPlGH.Paper.Section14PlusNarrowRun

/-!
# The shape code of a disc of Rule 1 from the program of its compressed local tensor (Lemma 14.36)

With the words of the expansions of the local tensors of the discs bounded at every node (`plusEntry_narrow`), the
program of the shape codes by the summaries of the values (`plusShapeCodeP_of_narrow`) needs only a program printing
the compressed local tensor in the port of every disc (C1) of the family of the disc of the root and a program printing
the word program of the expansion (`plusShapeCodeP_of_lamC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct (CExpr compressBits WordProgram wordNodeBits portWordAt)
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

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

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦𝐌" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The number of the label codes. -/
local notation "𝐝𝐋" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)

set_option maxHeartbeats 8000000 in
/-- **The shape code of a disc of Rule 1 from the program of its compressed local tensor** (Lemma 14.36, with Lemma 14.37): at a finite
family `brep` of local matrices whose lines contain the local matrix of the value, read with mirrors, of every
expression of the expansion at input and output words of length at most `N`, one program reads, at an input `x` whose
run ends with a record `r`, a position `t` in the family of the disc of the root of `r`, the index of an offset `ρ` and
the code of a labelling `μ` of the expansion `eΛ` of the local tensor in its port of a disc (C1) at the position `t`,
an index of the family whose member has in its line the local matrix of the value of `eΛ` at `ρ` and `μ`. -/
theorem plusShapeCodeP_of_lamC (S : Section14Concrete X Cp) (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X 𝐑 𝐞𝐱) (N nb : ℕ) (brep : Fin nb → (plusML X 𝐑 𝐞𝐱).LMat)
    (hbank : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)}
      (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v)
      (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) ((plusRD X 𝐑 𝐞𝐱).toMirrors e)),
      u.length ≤ N → v.length ≤ N →
        ∃ (i : Fin nb) (c : (routeLetters X).K.K),
          (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
            (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e) μ 1 1) = c • brep i)
    (lamC : Program (Input D × ℕ) (CExpr (plusRD X 𝐑 𝐞𝐱).signature) (prodBitEncoding (InputBits D) NB) compressBits)
    (hlamC : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
        ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step),
          Δ.family[t]? = some (δ, pos) →
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
            δ = .local p (some l) b →
            ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
              CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N → lamC.run (x, t) = flatten 𝐂 r.program l)
    (wsP : Program (Input D) WordProgram (InputBits D) (listBitEncoding wordNodeBits))
    (hws : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → wsP.run x = 𝐂.plusProgram r.program) :
    ∃ P : Program ((Input D × ℕ) × (ℕ × List (Fin 𝐝𝐋))) ℕ
        (prodBitEncoding (prodBitEncoding (InputBits D) NB) (prodBitEncoding NB (listBitEncoding (finBitEncoding 𝐝𝐋))))
        NB,
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step), Δ.family[t]? = some (δ, pos) →
            ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
              δ = .local p (some l) b →
              ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
                CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                  some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C))
                  (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) eΛ),
                  ∃ h : P.run ((x, t), ((Fintype.equivFin _ ρ : ℕ),
                      Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
                        (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)) eΛ μ)) < nb,
                    ∃ c : (routeLetters X).K.K,
                      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
                        (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors eΛ)
                        ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors eΛ μ) 1 1) = c • brep ⟨_, h⟩ := by
  have hsp : ∀ {w : Word} {B : ℕ}, (spellCode (catLs 𝐂) B w).isSome → (∀ a ∈ w, a ∈ catLs 𝐂) ∧ w.length ≤ B := by
    intro w B h
    obtain ⟨iw, hiw⟩ := Option.isSome_iff_exists.mp h
    have hg := spellCode_get (catLs 𝐂) B hiw
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [← hg] at ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact List.getElem_mem _
    · rw [← hg, List.length_map]; exact iw.2
  refine plusShapeCodeP_of_narrow X S Cp₀ finite hcoupon N nb brep hbank lamC wsP (catLs 𝐂) (plusBndM X N)
    (plusBndN X N) (fun x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw => ?_)
  obtain ⟨hports, hn⟩ := plusEntry_narrow X S N x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw
  exact ⟨hlamC x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw, hws x r root hout,
    fun q hq => hsp (hports q hq), hn⟩

end SymPlGH.Paper.Section14Record
