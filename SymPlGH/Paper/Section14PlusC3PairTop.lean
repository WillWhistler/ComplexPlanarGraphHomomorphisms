module

public import SymPlGH.Paper.Section14PlusC3PairValOn

/-!
# The top label of the key of a pairing is that of the paired disc (Lemma 14.52, proof of Lemma 14.36)

A pairing does not change the line of the disc it pairs: the word `Y^∨ Y` of the pairing has the trivial permutation, so
the twist of the composite is trivial, and consistent labels of the cap, built from natural coupons and readers, have the
top label `1` (`top_eq_one_of_natOrReads`). So at a key whose disc is a pairing, with the colour summands summed, the
top label of the key is that of the key of the paired disc (`plusKeyDiscSum_close_pair_top_on`,
`plusKeyDiscSum_rotate_pair_top_on`): the code of the key is the code of the paired disc.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

/-! ## The top label of consistent labels of natural coupons and readers -/

section TopOne

open SymPlGH.Evaluation.Odd.Record RecordDatum LiftedLetters
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S : CouponSignature n}

/-- **Coupons satisfying `good`, readers and identities**: every coupon of the expression satisfies `good`. -/
def NatOrReads (good : Fin S.coupons → Prop) : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => good k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => NatOrReads good f ∧ NatOrReads good g
  | _, _, .tensor f g => NatOrReads good f ∧ NatOrReads good g

theorem natOrReads_of_forcedBy (good : Fin S.coupons → Prop) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), SymPlGH.Record.Direct.ForcedBy good e → NatOrReads good e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => ⟨natOrReads_of_forcedBy good f h.1, natOrReads_of_forcedBy good g h.2⟩
  | _, _, .tensor f g, h => ⟨natOrReads_of_forcedBy good f h.1, natOrReads_of_forcedBy good g h.2⟩

variable {S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

theorem natOrReads_mapSig_leafIdent (good : Fin S'.coupons → Prop) :
    ∀ w : List (Fin n), NatOrReads good (Expr.mapSig f hin hout (leafIdent S w))
  | [] => trivial
  | [_] => trivial
  | _ :: b :: w => ⟨trivial, natOrReads_mapSig_leafIdent good (b :: w)⟩

theorem natOrReads_mapSig_readsOn (good : Fin S'.coupons → Prop) :
    ∀ w : List (Fin n), NatOrReads good (Expr.mapSig f hin hout (SymPlGH.Record.Direct.readsOn (S := S) w))
  | [] => trivial
  | _ :: w => ⟨trivial, natOrReads_mapSig_readsOn good w⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S₀ : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S₀.output k)) (WordIdx T.dim (S₀.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {act : H → R.Perms → R.Perms}

/-- **Consistent labels of an expression of natural coupons and readers have the top label `1`.** -/
theorem top_eq_one_of_natOrReads (hA : TwistLaws R A act) : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S₀ u v)
    (ℓ : Expr.Labels R.Perms readers e),
    NatOrReads (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) e →
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ → Expr.top e ℓ = 1
  | ρ, _, _, .coupon _, _, h, hc => hc (h ρ)
  | _, _, _, .id _, _, _, hc => hc
  | _, _, _, .read _, _, _, hc => hc
  | ρ, _, _, .comp f g, ℓ, h, hc => by
      change ℓ.1 = 1
      rw [hc.2.2, top_eq_one_of_natOrReads hA ρ g ℓ.2.2 h.2 hc.2.1,
        top_eq_one_of_natOrReads hA ρ f ℓ.2.1 h.1 hc.1, RecordDatum.act_one_right laws hA, one_mul]
  | ρ, _, _, .tensor f g, ℓ, h, hc => by
      change ℓ.1 = 1
      rw [hc.2.2, top_eq_one_of_natOrReads hA _ f ℓ.2.1 h.1 hc.1,
        top_eq_one_of_natOrReads hA ρ g ℓ.2.2 h.2 hc.2.1, RecordDatum.act_one_right laws hA, one_mul]

omit [Group H] in
theorem nodeTwist_pair_one [Group H] (σ : Fin n → H) (Lm pw Rm : List (Fin n)) (h : wordPerm σ pw = 1) (ρ : H) :
    nodeTwist σ (Lm ++ (pw ++ Rm)) (Lm ++ ([] ++ Rm)) ρ = 1 := by
  simp only [nodeTwist, leftLift, wordPerm_append, h, List.nil_append, mul_one]
  group

end TopOne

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  (((concreteCat X).plusProgram r₀.program)) (c)

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))


/-- The top label along an equality of expressions, at labels that agree. -/
theorem plus_top_transport {u v : List (Fin (𝐔).letters)} {e e' : Expr (𝐔).signature u v} (h : e = e')
    (l : Expr.Labels 𝐏 (𝐫𝐝) e) (l' : Expr.Labels 𝐏 (𝐫𝐝) e') (hl : HEq l l') : Expr.top e l = Expr.top e' l' := by
  subst h
  cases hl
  rfl

set_option maxHeartbeats 16000000 in
/-- **The top label of the key of a pairing of a closing is that of the key of the paired disc** (Lemma 14.52; the
pairing does not change the line): at a key whose disc is the pairing `.pairing da Lw Y Rw pp` of the cap of the port
`qp`, `Y` of old letters, with the colour summands summed, when the labels of the key are consistent at its lift, its
top label is the top label of the key of `da` at the position followed by `compL` and the same station. -/
theorem plusKeyDiscSum_close_pair_top_on {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hpp : pp.expr = .cap qp) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (((concreteCat X).plusProgram r₀.program)) t.hE z = some ℓ)
    (hcons : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
      ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (hex.choose.lab z)))) :
    (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t k (words := words)).top ℓ =
      (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
        (words := words)).top ℓ := by
  obtain ⟨u, eD, pD, hD, hE, hfree, -⟩ :=
    plusKey_close_colourFree_on X (hid r₀ t) h hdk hv hk hpp hold hex.choose hex.choose_spec
  rw [plusKeyDiscSumOn_top_of X hid frZ dfl (plusColourCqOn X) hex hz,
    plusKeyDiscSumOn_top_of X hid frZ dfl (plusColourCqOn X) hex' hz]
  have hsp := hex.choose_spec
  have hsp' := hex'.choose_spec
  generalize hex.choose = d at *
  generalize hex'.choose = d' at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  obtain ⟨du', dv', de', dps', dW', dob', dlab'⟩ := d'
  have h1 := congrArg Sigma.fst hE
  simp only at h1
  subst h1
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp hE
  have h2' := eq_of_heq h2
  have h3 := congrArg Sigma.fst h2'
  simp only at h3
  subst h3
  obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.mp h2'
  have h4' := eq_of_heq h4
  subst h4'
  have hsub : subAt
      (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) eD)
          dlab
      [Step.compL] = some ⟨_, _, eD, fun z => (dlab z).2.1⟩ :=
    subAt_nil (Z := t.Tuple) eD (fun z => (dlab z).2.1)
  have hin := DiscAt.of_subAt (𝐓𝐋𝐔).σ [Step.compL] _ dlab (leftLift (𝐓𝐋𝐔).σ dW 1) eD _ hsub
  have htr := DiscAt.trans hin hsp.2
  obtain ⟨hs, -, -, -⟩ := DiscAt.unique htr hsp'.2
  have g1 := congrArg Sigma.fst hs
  simp only at g1
  subst g1
  obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp hs
  have g2' := eq_of_heq g2
  have g3 := congrArg Sigma.fst g2'
  simp only at g3
  subst g3
  obtain ⟨-, g4⟩ := Sigma.mk.inj_iff.mp g2'
  have g4' := eq_of_heq g4
  have g5 := congrArg Sigma.fst g4'
  simp only at g5
  subst g5
  obtain ⟨-, g6⟩ := Sigma.mk.inj_iff.mp g4'
  have g6' := eq_of_heq g6
  subst g6'
  dsimp only at hcons ⊢
  -- the readers of the cap are kept
  have eT := closeTermE_dropReads (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨)
    (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) eD (fun i => (𝐜𝐪 r₀) (i + dob)) hfree
  obtain ⟨μ, hμ, -⟩ := plus_stationRow_eq_expr X eT (dropLab (fun i => (𝐜𝐪 r₀) (i + dob)) _ (dlab z))
  have hc' := plus_consistent_eq_expr X eT _ μ hμ _ hcons
  have htop : Expr.top
      (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) eD)
      (dlab z) = μ.1 :=
    (top_dropLab _ _ _).symm.trans (plus_top_transport X eT _ μ hμ)
  have hT2 : dropReads (fun i => (fun i => (𝐜𝐪 r₀) (i + dob)) (i + (1 + Expr.arity eD)))
      (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
        (Expr.tensor (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) (portWordAt (((concreteCat X).plusProgram r₀.program)) qp))
          (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))) =
      Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
        (Expr.tensor (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) (portWordAt (((concreteCat X).plusProgram r₀.program)) qp))
          (leafIdent (𝐔).signature (Rw.map 𝐥𝐨))) :=
    dropReads_eq_self_of_readSlots _ _ hfree
  have h21 : μ.2.1 = dropLab (fun i => (𝐜𝐪 r₀) (i + 1 + dob)) eD (dlab z).2.1 := by
    have := (prod_snd_fst_of_heq (dropLab (fun i => (𝐜𝐪 r₀) (i + dob)) _ (dlab z)) μ hμ
      (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) hT2)).symm
    exact this
  obtain ⟨-, hct, hroot⟩ := hc'
  have hnat : NatOrReads (fun k => ∀ ρ, (𝐓𝐃).LiftNatural (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) ρ k)
      ((𝐔).toMirrors (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
        (Expr.tensor (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) (portWordAt (((concreteCat X).plusProgram r₀.program)) qp))
          (leafIdent (𝐔).signature (Rw.map 𝐥𝐨))))) :=
    ⟨natOrReads_mapSig_leafIdent _ _ _ _ _, ⟨⟨natOrReads_mapSig_readsOn _ _ _ _ _,
      natOrReads_of_forcedBy _ _ (mirrors_wordCap_props (𝐔) 𝐥𝐨 (𝐡𝐝) (plusLoopCaps X (routeTyping X) (concExtra X))
        (fun _ => rfl) (fun _ => rfl) _).1⟩, natOrReads_mapSig_leafIdent _ _ _ _ _⟩⟩
  have htail := top_eq_one_of_natOrReads (plusTwist_lawsAct X (routeTyping X) (concExtra X)) _ _ _ hnat hct
  have hpw : wordPerm (𝐓𝐋𝐔).σ ((WordNode.dualWord (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) ++
      portWordAt (((concreteCat X).plusProgram r₀.program)) qp).map 𝐥𝐨) = 1 := by
    rw [← bendWord_reverse_map (plusLoopCaps X (routeTyping X) (concExtra X)) 𝐥𝐨 (fun x => (𝐡𝐝 x).symm)]
    exact wordPerm_bendWord _ _
  rw [htop]
  change ((𝐔).labelsToMirrors _ μ).1 = _
  refine hroot.trans ?_
  refine (congrArg (fun x : 𝐏 => x * _) htail).trans ?_
  refine (one_mul _).trans ?_
  refine (congrArg (fun s => (𝐚𝐜𝐭) s _) (nodeTwist_pair_one _ _ _ _ hpw _)).trans ?_
  refine (plusAct_one X (routeTyping X) (concExtra X) _).trans ?_
  refine (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ _).trans ?_
  exact (congrArg (Expr.top _) h21).trans (top_dropLab _ _ _)

set_option maxHeartbeats 16000000 in
/-- **The top label of the key of a pairing of a rotation is that of the key of the paired disc** (Lemma 14.52; the
pairing does not change the line): at a key whose disc is the pairing `.pairing da Lw Y Rw pp` of the cap of the leaf
ports of the listed string `Yr`, `Y` of old letters, with the colour summands summed, when the labels of the key are consistent at its lift, its
top label is the top label of the key of `da` at the position followed by `compL` and the same station. -/
theorem plusKeyDiscSum_rotate_pair_top_on {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw Yr : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp)
    (hpp : pp.expr = (concreteCat X).capPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Yr))
    (hYr : (concreteCat X).Listed Yr) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (((concreteCat X).plusProgram r₀.program)) t.hE z = some ℓ)
    (hcons : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
      ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (hex.choose.lab z)))) :
    (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t k (words := words)).top ℓ =
      (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
        (words := words)).top ℓ := by
  obtain ⟨u, eD, pD, hD, hE, hfree, -⟩ :=
    plusKey_rotate_colourFree_on X (hid r₀ t) h hdk hv hk hpp hYr hold hex.choose hex.choose_spec
  rw [plusKeyDiscSumOn_top_of X hid frZ dfl (plusColourCqOn X) hex hz,
    plusKeyDiscSumOn_top_of X hid frZ dfl (plusColourCqOn X) hex' hz]
  have hsp := hex.choose_spec
  have hsp' := hex'.choose_spec
  generalize hex.choose = d at *
  generalize hex'.choose = d' at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  obtain ⟨du', dv', de', dps', dW', dob', dlab'⟩ := d'
  have h1 := congrArg Sigma.fst hE
  simp only at h1
  subst h1
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp hE
  have h2' := eq_of_heq h2
  have h3 := congrArg Sigma.fst h2'
  simp only at h3
  subst h3
  obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.mp h2'
  have h4' := eq_of_heq h4
  subst h4'
  have hsub : subAt
      (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD)
          dlab
      [Step.compL] = some ⟨_, _, eD, fun z => (dlab z).2.1⟩ :=
    subAt_nil (Z := t.Tuple) eD (fun z => (dlab z).2.1)
  have hin := DiscAt.of_subAt (𝐓𝐋𝐔).σ [Step.compL] _ dlab (leftLift (𝐓𝐋𝐔).σ dW 1) eD _ hsub
  have htr := DiscAt.trans hin hsp.2
  obtain ⟨hs, -, -, -⟩ := DiscAt.unique htr hsp'.2
  have g1 := congrArg Sigma.fst hs
  simp only at g1
  subst g1
  obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp hs
  have g2' := eq_of_heq g2
  have g3 := congrArg Sigma.fst g2'
  simp only at g3
  subst g3
  obtain ⟨-, g4⟩ := Sigma.mk.inj_iff.mp g2'
  have g4' := eq_of_heq g4
  have g5 := congrArg Sigma.fst g4'
  simp only at g5
  subst g5
  obtain ⟨-, g6⟩ := Sigma.mk.inj_iff.mp g4'
  have g6' := eq_of_heq g6
  subst g6'
  dsimp only at hcons ⊢
  -- the readers of the cap are kept
  have eT := rotTermE_dropReads (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD (fun i => (𝐜𝐪 r₀) (i + dob)) hfree
  obtain ⟨μ, hμ, -⟩ := plus_stationRow_eq_expr X eT (dropLab (fun i => (𝐜𝐪 r₀) (i + dob)) _ (dlab z))
  have hc' := plus_consistent_eq_expr X eT _ μ hμ _ hcons
  have htop : Expr.top
      (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD)
      (dlab z) = μ.1 :=
    (top_dropLab _ _ _).symm.trans (plus_top_transport X eT _ μ hμ)
  have hT2 : dropReads (fun i => (fun i => (𝐜𝐪 r₀) (i + dob)) (i + (1 + Expr.arity eD)))
      (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
        (Expr.tensor (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr)
          (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))) =
      Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
        (Expr.tensor (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr)
          (leafIdent (𝐔).signature (Rw.map 𝐥𝐨))) :=
    dropReads_eq_self_of_readSlots _ _ hfree
  have h21 : μ.2.1 = dropLab (fun i => (𝐜𝐪 r₀) (i + 1 + dob)) eD (dlab z).2.1 := by
    have := (prod_snd_fst_of_heq (dropLab (fun i => (𝐜𝐪 r₀) (i + dob)) _ (dlab z)) μ hμ
      (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) hT2)).symm
    exact this
  obtain ⟨-, hct, hroot⟩ := hc'
  have hA' := plusTwist_lawsAct X (routeTyping X) (concExtra X)
  have htail : Expr.top ((𝐔).toMirrors (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
      (Expr.tensor (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))))
      ((𝐔).labelsToMirrors _ μ).2.2 = (1 : 𝐏) := by
    obtain ⟨hcA, ⟨hcB, hcC, hBC⟩, hABC⟩ := hct
    have hA1 := top_eq_one_of_natOrReads hA' _ _ _ (natOrReads_mapSig_leafIdent _ _ _ _ _) hcA
    have hB1 := (capChain_rotE (𝐔) 𝐥𝐨 (𝐡𝐝) (plusLoopCaps X (routeTyping X) (concExtra X)) (fun _ => rfl)
      (fun _ => rfl) (hreaders := 𝐡𝐫) hA' (plus_twistsLettersU X (routeTyping X) (concExtra X)) Yr _ _ hcB).2.1
    have hC1 := top_eq_one_of_natOrReads hA' _ _ _ (natOrReads_mapSig_leafIdent _ _ _ _ _) hcC
    refine hABC.trans ?_
    rw [hA1, one_mul]
    refine (congrArg _ hBC).trans ?_
    refine (congrArg (fun x : 𝐏 => (𝐚𝐜𝐭) _ (x * _)) hB1).trans ?_
    refine (congrArg (fun x : 𝐏 => (𝐚𝐜𝐭) _ ((1 : 𝐏) * (𝐚𝐜𝐭) _ x)) hC1).trans ?_
    rw [RecordDatum.act_one_right (𝐥𝐰) hA', one_mul, RecordDatum.act_one_right (𝐥𝐰) hA']
  have hpw : wordPerm (𝐓𝐋𝐔).σ (rotWord (𝐔) 𝐥𝐨 Yr) = 1 := by
    rw [rotWord_eq, ← bendWord_reverse_map (plusLoopCaps X (routeTyping X) (concExtra X)) 𝐥𝐨 (fun x => (𝐡𝐝 x).symm)]
    exact wordPerm_bendWord _ _
  rw [htop]
  change ((𝐔).labelsToMirrors _ μ).1 = _
  refine hroot.trans ?_
  refine (congrArg (fun x : 𝐏 => x * _) htail).trans ?_
  refine (one_mul _).trans ?_
  refine (congrArg (fun s => (𝐚𝐜𝐭) s _) (nodeTwist_pair_one _ _ _ _ hpw _)).trans ?_
  refine (plusAct_one X (routeTyping X) (concExtra X) _).trans ?_
  refine (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ _).trans ?_
  exact (congrArg (Expr.top _) h21).trans (top_dropLab _ _ _)

end SymPlGH.Paper.Section14Record
