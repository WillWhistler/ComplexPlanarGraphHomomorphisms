module

public import SymPlGH.Paper.Section14PlusC1BankNe
public import SymPlGH.Paper.Section14PlusC1LabCode
public import SymPlGH.Paper.Section14PlusC1BankVec

/-!
# The nodes of the local tensor of a disc of Rule 1, as a program (proof of Lemma 14.36)

At a disc (C1) of the family of the disc of the root whose expansion has short strings, the nodes in prefix order of
the expansion of its local tensor are printed by one program (`c1NodesP_exists`), and every node has short words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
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



open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run)

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option maxHeartbeats 4000000 in
/-- **The nodes of the local tensor in the port of a disc (C1) of the family of the disc of the root, as a program**
(Lemma 14.36): at a disc whose expansion has strings of at most `N` letters, the nodes in prefix order of the expansion
of its local tensor, every node of which has words of at most `plusBndN X N` letters. -/
theorem c1NodesP_exists (N : ℕ) :
    ∃ P : Program (Input D × ℕ) (List (NTok (plusRD X 𝐑 𝐞𝐱).letters (plusRD X 𝐑 𝐞𝐱).signature.coupons (plusBndN X N)))
        (prodBitEncoding (InputBits D) NB) (listBitEncoding (ntokBits (plusBndN X N) (S₀ := (plusRD X 𝐑 𝐞𝐱).signature))),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step),
            Δ.family[t]? = some (δ, pos) →
            ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)))
              (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
              δ = .local p (some l) b →
              ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
                CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                  some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                P.run (x, t) = preN (plusBndN X N) eΛ ∧ Narrow (plusBndN X N) eΛ := by
  classical
  obtain ⟨lamC, hlamC⟩ := discLamC_exists X H.concrete H.mapCosts
    (detTreeP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)
      (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm) N
  let N' := plusBndN X N
  let B := plusBndM X N
  let Ls := catLs 𝐂
  let keyP := (localKeyP Ls B (plusTrLabel X 𝐑) (S := (plusRD X 𝐑 𝐞𝐱).signature)).comp
    (((plusDiscWsP X H.concrete).comp (projectFirst (InputBits D) NB)).fanout lamC)
  refine ⟨(preKeyP Ls B (plusTrLabel X 𝐑) N' (plusX X 𝐑 𝐞𝐱)).comp keyP, ?_⟩
  intro x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw
  obtain ⟨hports, hn⟩ := plusEntry_narrow X H.concrete N x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw
  have hc := hlamC x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw
  have hws := plusDiscWsP_run X H.concrete hout
  have htab : ∀ l u v, l ≠ plusTrLabel X 𝐑 → (plusX X 𝐑 𝐞𝐱).table l u v = none := fun l u v hl => by
    show plusTableT X 𝐑 𝐞𝐱 l u v = none
    simp [plusTableT, hl]
  refine ⟨?_, hn⟩
  simp only [keyP, Program.comp_run, Program.fanout_run, projectFirst_run, localKeyP_run, hc, hws]
  exact preKeyP_localKey Ls B (plusTrLabel X 𝐑) N' (plusX X 𝐑 𝐞𝐱) htab _ _ hexp hports

/-- The labels with mirrors at the local matrix of a dropped local tensor. -/
local notation "𝐋𝐌" u:max ρ:max e:max μ:max => (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌)
  (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e)
  ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors e μ) 1 1)

set_option maxHeartbeats 4000000 in
/-- **The members printed for the local labels** (Lemma 14.36, with Lemma 14.37): at a local tensor `eΛ` whose nodes
the program of the nodes prints at the address of the key, with the bank program spanning every value of the dropped
local tensor with a nonzero scalar, the member printed for the local label `l` spans, with a nonzero scalar, the local
matrix of the dropped local tensor at the completion of the prescription of `l` read down. -/
theorem c1BankVecP_spec {N nb r : ℕ} [NeZero nb] (brep : Fin nb → (plusML X 𝐑 𝐞𝐱).LMat)
    (nodesP : Program (Input D × ℕ) (List (NTok (plusRD X 𝐑 𝐞𝐱).letters (plusRD X 𝐑 𝐞𝐱).signature.coupons
      (plusBndN X N))) (prodBitEncoding (InputBits D) NB)
      (listBitEncoding (ntokBits (plusBndN X N) (S₀ := (plusRD X 𝐑 𝐞𝐱).signature))))
    (bankQ : Program ((Input D × ℕ) × (ℕ × List Bool × List (Fin 𝐝𝐋))) ℕ
        (prodBitEncoding (prodBitEncoding (InputBits D) NB)
          (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding (finBitEncoding 𝐝𝐋))))) NB)
    {I : Type} {eI : BitEncoding I} (addrP : Program I (Input D × ℕ) eI (prodBitEncoding (InputBits D) NB))
    (rhoIdxP : Program I ℕ eI NB) (qsP : Program I (List Bool) eI (listBitEncoding BB))
    (presP : Program (ℕ × (ℕ × I)) (Option (Fin 𝐝𝐋)) (prodBitEncoding NB (prodBitEncoding NB eI))
      (optionBitEncoding (finBitEncoding 𝐝𝐋)))
    (liftP : Program I (Equiv.Perm (ClassVariant D DL DR C)) eI (stkBits (α := Equiv.Perm (ClassVariant D DL DR C))))
    (y : I) {x : Input D} {t : ℕ} (haddr : addrP.run y = (x, t))
    {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w)
    (hnodes : nodesP.run (x, t) = preN (plusBndN X N) eΛ) (hn : Narrow (plusBndN X N) eΛ)
    (hbankQ : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (qs : List Bool)
      (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) (dropReads (fun j => qs.getD j false) eΛ)),
      ∃ h : bankQ.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs,
          Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
            (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a))
            (dropReads (fun j => qs.getD j false) eΛ) μ)) < nb,
        ∃ c : (routeLetters X).K.K, c ≠ 0 ∧ (𝐋𝐌 u ρ (dropReads (fun j => qs.getD j false) eΛ) μ) = c • brep ⟨_, h⟩)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hρ : rhoIdxP.run y = (Fintype.equivFin _ ρ : ℕ))
    (pres : ℕ → ℕ → Option (Fin 𝐝𝐋)) (hpres : ∀ k l, presP.run (k, (l, y)) = pres l k) (l : Fin r) :
    ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      (𝐋𝐌 u ρ (dropReads (fun j => (qsP.run y).getD j false) eΛ)
        (dropLab (fun j => (qsP.run y).getD j false) eΛ
          (fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
            (pres l) (liftP.run y) eΛ))) =
      c • brep ((c1BankVecP bankQ addrP rhoIdxP qsP
        (c1LabCodeP (plusBndN X N) (nodesP.comp addrP) qsP (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
          (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
          (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)) presP liftP)
        r nb).run y l) := by
  have hcode : ∀ l' : ℕ, (c1LabCodeP (plusBndN X N) (nodesP.comp addrP) qsP (𝐓𝐋𝐔).σ
      (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
      (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)) presP liftP).run
        (l', y) = Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
          (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a))
          (dropReads (fun j => (qsP.run y).getD j false) eΛ)
          (dropLab (fun j => (qsP.run y).getD j false) eΛ
            (fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
              (pres l') (liftP.run y) eΛ)) :=
    fun l' => c1LabCodeP_eq (plusBndN X N) (nodesP.comp addrP) qsP _ _ _ _ _ presP liftP l' y eΛ hn (pres l')
      (by rw [Program.comp_run, haddr, hnodes]) (fun k => hpres k l')
  have hone : ∀ l' : Fin r, ∃ h : c1BankOne bankQ addrP rhoIdxP qsP (c1LabCodeP (plusBndN X N) (nodesP.comp addrP) qsP
      (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
      (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)) presP liftP) y l' < nb,
      ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
        (𝐋𝐌 u ρ (dropReads (fun j => (qsP.run y).getD j false) eΛ)
          (dropLab (fun j => (qsP.run y).getD j false) eΛ
            (fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
              (pres l') (liftP.run y) eΛ))) = c • brep ⟨_, h⟩ := by
    intro l'
    unfold c1BankOne
    rw [haddr, hρ, hcode]
    exact hbankQ ρ (qsP.run y) _
  rw [c1BankVecP_run bankQ addrP rhoIdxP qsP _ r nb y (fun l' => (hone l').1)]
  obtain ⟨h, c, hc, he⟩ := hone l
  exact ⟨c, hc, he⟩

end SymPlGH.Paper.Section14Record
