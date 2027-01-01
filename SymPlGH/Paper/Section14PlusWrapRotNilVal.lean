module

public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyOn
public import SymPlGH.Paper.Section14PlusWrapBandKeyValOn
public import SymPlGH.Paper.Section14PlusC3RootRouteDom
public import SymPlGH.Paper.Section14PlusDiscWrapIdentityBandOn
public import SymPlGH.Paper.Section14PlusWrapRotNilIds
public import SymPlGH.Paper.Section14PlusDiscBandExpandAll

/-!
# The key of a wrap of a rotation with identity sides, as a band (proof of Lemma 14.36, Rule 2)

A wrap of the disc of a rotated form whose two sides are identities (`rotWrap none none q`) is the disc
`.wrap [] Y (rotChi none none q) da`: the empty port, the string `Y` of the port `q`, and as its crossings the composite
`(1_[] ⊗ 1_Y) ; (1_Y ⊗ 1_[])` of identities (`rotChi_none_none`). Its expansion is that of a crossing wrap whose port
is the empty identity and whose crossings are an expression of identities (`idOnly_rotNil_chi`). So at every tuple
naming the labels with its codes in the route domain, the value of its key is the station row of the expansion of the
wrap by the band `Y` round the wrapped disc, its readers at the colour turns replaced at their coordinates in the
closed expression, at consistent labels carrying the labels of the wrapped disc (`plusKeyDiscSumOn_rotNil_val`). The
key of the wrapped disc at the position followed by `wrapSteps` has the value of the wrapped disc at these labels
(`plusKeyDiscSumOn_rotNil_inner_val`). These are the facts of a band at the key (Lemma 14.51 along the band `Y`).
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
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The read cups of the letters. -/
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)
/-- The left letters of a band. -/
local notation "𝐋𝐰" Y => bandLeftW (𝐥𝐨) Y
/-- The right letters of a band. -/
local notation "𝐑𝐝" Y => bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y
/-- The expansion of a wrap with the empty port and the crossings `chiE` round `ed`. -/
local notation "𝐘𝐍" Y => wrapYE (Expr.id (S := (𝐔).signature) []) (bandCupE (𝐫𝐜) Y) (idsE (𝐋𝐰 Y)) (idsE (𝐑𝐝 Y))

/-! ## The crossings of a wrap with identity sides -/

/-- **The crossings of a wrap of a rotation with identity sides** are the composite `(1_[] ⊗ 1_Y) ; (1_Y ⊗ 1_[])` of
identities, `Y` the string of the port. -/
theorem rotChi_none_none (wsr : WordProgram) (p : ℕ × Bool) :
    rotChi (concreteCat X) wsr none none p =
      .comp (.tensor (.ident []) (.ident ((concreteCat X).pws wsr [p])))
        (.tensor (.ident ((concreteCat X).pws wsr [p])) (.ident [])) := rfl

set_option maxHeartbeats 4000000 in
/-- An expansion of the identities of the leaves of a string of listed letters is an expression of identities. -/
theorem idOnly_of_idPorts_expand (wsr : WordProgram) (w : List Letter) (hw : ∀ a ∈ w, a ∈ (concreteCat X).letters)
    {E : Σ u v, Expr (𝐔).signature u v} {ps : List ℕ}
    (h : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram wsr)
      ((concreteCat X).idPorts wsr (Section14Composite.leafPorts (concreteCat X) wsr w)) = some (E, ps)) :
    Expr.IdOnly E.2.2 := by
  have h2 := (plus_idPorts_expand X (routeTyping X) (concExtra X) (concreteCat X) wsr w hw).symm.trans h
  obtain ⟨h3, -⟩ := Prod.mk.inj (Option.some.inj h2)
  subst h3
  exact idOnly_idsE _

set_option maxHeartbeats 4000000 in
/-- **The crossings of a wrap with identity sides expand to an expression of identities.** -/
theorem idOnly_rotNil_chi (wsr : WordProgram) (Yw : List Letter) (hw : ∀ a ∈ Yw, a ∈ (concreteCat X).letters)
    {E : Σ u v, Expr (𝐔).signature u v} {ps : List ℕ}
    (h : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram wsr)
      (flatten (concreteCat X) wsr
        (.comp (.tensor (.ident []) (.ident Yw)) (.tensor (.ident Yw) (.ident [])))) = some (E, ps)) :
    Expr.IdOnly E.2.2 := by
  have hn : ∀ a ∈ ([] : List Letter), a ∈ (concreteCat X).letters := fun a ha => absurd ha List.not_mem_nil
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, hE, -⟩ := expandVars_comp_inv h
  obtain ⟨_, _, _, _, e1, e2, _, _, h1, h2, he, -⟩ := expandVars_tensor_inv hf
  obtain ⟨_, _, _, _, e3, e4, _, _, h3, h4, he', -⟩ := expandVars_tensor_inv hg
  have i1 := idOnly_of_idPorts_expand X wsr [] hn h1
  have i2 := idOnly_of_idPorts_expand X wsr Yw hw h2
  have i3 := idOnly_of_idPorts_expand X wsr Yw hw h3
  have i4 := idOnly_of_idPorts_expand X wsr [] hn h4
  have ie : Expr.IdOnly e :=
    (congrArg (fun F : Σ u v, Expr (𝐔).signature u v => Expr.IdOnly F.2.2) he).mpr ⟨i1, i2⟩
  have ie' : Expr.IdOnly e' :=
    (congrArg (fun F : Σ u v, Expr (𝐔).signature u v => Expr.IdOnly F.2.2) he').mpr ⟨i3, i4⟩
  rw [hE]
  exact ⟨ie, ie'⟩

omit [Nonempty (Fin q)] [Fintype 𝐕] [DecidableEq 𝐕] in
/-- An expression of identities read in another signature is an expression of identities. -/
theorem idOnly_mapSig {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e → Expr.IdOnly (Expr.mapSig f hin hout e)
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f' g, h => ⟨idOnly_mapSig f hin hout f' h.1, idOnly_mapSig f hin hout g h.2⟩
  | _, _, .tensor f' g, h => ⟨idOnly_mapSig f hin hout f' h.1, idOnly_mapSig f hin hout g h.2⟩

section LabEqBand

variable {L' : PlanarCounting.Statement.ExactFieldPresentation} {R' : RecordDatum L'} {n : ℕ}
  {S : CouponSignature n} {readers : Fin n → ℕ}

omit [Nonempty (Fin q)] [Fintype 𝐕] [DecidableEq 𝐕] in
/-- Labels carried along two equalities of expressions are carried along their composite. -/
theorem labEq_labEq {u v : List (Fin n)} {D D' D'' : Expr S u v} (h : D = D') (h' : D' = D'')
    (μ : Expr.Labels R'.Perms readers D) : labEq h' (labEq h μ) = labEq (h.trans h') μ := by
  subst h h'
  rfl

omit [Nonempty (Fin q)] [Fintype 𝐕] [DecidableEq 𝐕] in
/-- The labels of the wrapped disc of a wrap by a band are kept by carrying the labels along an equality of the cups. -/
theorem bandIn_inner_labEq {l r m w : List (Fin n)} {cupE cupE' : Expr S [] m} (hc : cupE = cupE')
    (Bin : Expr S (l ++ r) (l ++ r)) (IL : Expr S l l) (IR : Expr S r r) (Yd : Expr S [] w) (h : l ++ r = [] ++ m)
    (hE : bandIn cupE Bin IL IR Yd h = bandIn cupE' Bin IL IR Yd h)
    (ν : Expr.Labels R'.Perms readers (bandIn cupE Bin IL IR Yd h)) :
    (castSourceLabInv h _ (labEq hE ν).2.2).2.2.2.2.2.1 = (castSourceLabInv h _ ν.2.2).2.2.2.2.2.1 := by
  subst hc
  rfl

end LabEqBand

/-! ## The key of a wrap with identity sides -/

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

set_option maxHeartbeats 64000000 in
/-- **The value of the key of a wrap of a rotation with identity sides, as a band** (Lemma 14.51 along the band `Y`, in
Rule 2 of the proof of Lemma 14.36): at a key whose disc is `.wrap [] Y (rotChi none none q) da` with `Y` the
string of the port `q`, of listed old letters with listed duals, whose lift is the lift of the data of its disc, the
expansion of the key is the crossing wrap `wrapYE` with the empty port, the cups of `Y`, crossings `chiE` that are an
expression of identities and the expansion `ed` of `da`, standing with labels `lab` at the position of the key at the
coordinate `o`. At every tuple naming the labels `ℓ` with its codes in the route domain, the value of the key is the
station row of the expansion `plusBandX Y ed'` of the wrap by the band `Y` round `ed'`, the expansion `ed` with its
readers at the colour turns past its coordinate in the closed expression replaced, at labels `μ` that are consistent
and carry the labels of the wrapped disc read off the labels of the crossing wrap. -/
theorem plusKeyDiscSumOn_rotNil_val {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    (hlift : ∀ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k → k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Y : List Letter}
    {p : ℕ × Bool} (hk : k.1 = .wrap [] Y (rotChi (concreteCat X) r₀.program none none p) da)
    (hYp : (concreteCat X).pws r₀.program [p] = Y)
    (hY : ∀ a ∈ Y, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) :
    ∃ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (chiE : Expr (𝐔).signature ([] ++ (𝐋𝐰 Y)) ((𝐋𝐰 Y) ++ []))
      (h₁ : ([] ++ (𝐋𝐰 Y)) ++ (𝐑𝐝 Y) = [] ++ bandCupW (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Y)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) ((𝐘𝐍 Y) chiE ed h₁)) (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) ∧
        Expr.IdOnly chiE ∧
        DiscAt (𝐓𝐋𝐔).σ ((𝐘𝐍 Y) chiE ed h₁) lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o
          (leftLift (𝐓𝐋𝐔).σ W 1) ∧
        k.2.2.1 = leftLift (𝐓𝐋𝐔).σ W 1 ∧
        ∀ (z : t.Tuple) (ℓ : PlusTextLabOn t), plusLab ws t.hE z = some ℓ → PlusRouteDomAt ws t.hE z →
          ∃ μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Y
              (dropReads (fun i => (𝐜𝐪 r₀) (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + o))
                ed))),
            (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
                (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ =
              stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
                ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Y
                  (dropReads (fun i => (𝐜𝐪 r₀) (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + o))
                    ed))) μ
                (frontOfNums ((𝐋𝐰 Y) ++ (vd ++ (𝐑𝐝 Y))) (frZ r₀ t k z)) (frontOfNums_letters _ _) k.2.2.2 ∧
            (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
              ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Y
                (dropReads (fun i => (𝐜𝐪 r₀) (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + o))
                  ed))) μ ∧
            plusBandInner Y (dropReads (fun i => (𝐜𝐪 r₀)
                (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + o)) ed) μ =
              wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE ed h₁
                (lab z)) := by
  have hval := fun (z : t.Tuple) (ℓ : PlusTextLabOn t) (hz : plusLab ws t.hE z = some ℓ) =>
    plusKeyDiscSumOn_val_of X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
      (concreteCat X) (Record.program r₀) ws c) (words := words) hex hz
  have hdv := hex.choose_spec
  have hl := hlift _ hdv
  generalize hex.choose = d at hval hdv hl
  have he := hdv.1
  change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
    (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) = _ at he
  rw [hk] at he
  subst hws
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, hD, ⟨pP, hP⟩, ⟨pC, hC⟩, ⟨pχ, hχ⟩, hE⟩ :=
    plusCross_expand X (routeTyping X) (concExtra X) (concreteCat X) r₀.program [] Y _ hY da he
  have iP := (plus_idPorts_expand X (routeTyping X) (concExtra X) (concreteCat X) r₀.program []
    (fun a ha => absurd ha List.not_mem_nil)).symm.trans hP
  obtain ⟨hP1, -⟩ := Prod.mk.inj (Option.some.inj iP)
  cases hP1
  have iC := (plus_cupPorts_expand_all X (routeTyping X) (concExtra X) (concreteCat X) r₀.program Y
    (fun a ha => (hY a ha).1)).symm.trans hC
  obtain ⟨hC1, -⟩ := Prod.mk.inj (Option.some.inj iC)
  cases hC1
  rw [rotChi_none_none, hYp] at hχ
  have hχI : Expr.IdOnly chiE := idOnly_rotNil_chi X r₀.program Y (fun a ha => (hY a ha).1) hχ
  have hup : up = [] := by
    have h0 := congrArg List.length (Expr.IdOnly.eq chiE hχI)
    simp only [List.length_append, List.length_nil, List.length_map] at h0
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hup
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  simp only at hE hval hdv hl
  cases hE
  have hfk : ∀ {Y : Word}, (concreteCat X).Listed (Y ++ dualStr (𝐊 r₀) Y) →
      (∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) → ∀ {j : ℕ} {a : Fin (𝐔).letters},
      a ∈ (Y ++ dualStr (𝐊 r₀) Y).map 𝐥𝐨 → (Expr.kindIdx t.E).getD j 0 = a.succ →
        plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
          ((concreteCat X).plusProgram r₀.program) c j = false := by
    intro Y hl hold j a ha hk
    by_contra hc
    obtain ⟨a', ha', hc'⟩ := plusColourCoords_kind (Cat := concreteCat X) (r := r₀) (plusCatalogue_lettersApart X _ _)
      (plusCatalogue_wordsListed X _ _ r₀.program) t.hE (Bool.eq_true_of_not_eq_false hc)
    have e : a' = a := Fin.succ_injective _ (ha'.symm.trans hk)
    subst e
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rw [plus_colF_old X (hl b hb) (old_of_mem_pair X hold r₀ hb)] at hc'
    cases hc'
  have hpl : (concreteCat X).Listed (Y ++ dualStr (𝐊 r₀) Y) := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact (hY b hb).1
    · rw [dualStr_eq] at hb
      simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      exact (hY c hc).2
  have hdisc := DiscAt.kindIdx_getD hdv.2
  have hfree : ∀ i ∈ readSlots (Expr.tensor (Expr.id (S := (𝐔).signature) []) (bandCupE (𝐫𝐜) Y)),
      plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
        ((concreteCat X).plusProgram r₀.program) c (i + 1 + dob) = false := by
    intro i hi
    obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? _ hk0
    have haw : a ∈ (Y ++ dualStr (𝐊 r₀) Y).map 𝐥𝐨 := by
      rw [dualStr_eq]
      exact readLetters_plusBandCup X Y (List.mem_of_getElem? ha)
    have hlt : i + 1 < Expr.arity ((𝐘𝐍 Y) chiE ed h₁) := by
      have := readSlots_lt _ i hi
      show i + 1 < 1 + Expr.arity (Expr.tensor (Expr.id (S := (𝐔).signature) []) (bandCupE (𝐫𝐜) Y)) + _
      omega
    refine hfk hpl hold haw ?_
    rw [hdisc.2 _ hlt]
    change (Expr.kindIdx (Expr.comp (Expr.tensor (Expr.id (S := (𝐔).signature) []) (bandCupE (𝐫𝐜) Y)) _)).getD _ 0 = _
    rw [kindIdx_comp_left _ _ (readSlots_lt _ i hi)]
    exact hka
  have hcupM : (𝐔).toMirrors (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
      (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c
        (i + (2 + Expr.arity (Expr.id (S := (𝐔).signature) [])) + dob)) (bandCupE (𝐫𝐜) Y)) =
      bandCupE (fun x => (𝐔).toMirrors (𝐫𝐜 x)) Y := by
    rw [dropReads_eq_self_of_readSlots _ _ ?_]
    · exact mapSig_bandCupE _ _ _ (𝐫𝐜) Y
    · intro j hj
      have h2 := hfree (j + (1 + Expr.arity (Expr.id (S := (𝐔).signature) [])))
        (List.mem_append_right _ (List.mem_map_of_mem hj))
      have e1 : j + (2 + Expr.arity (Expr.id (S := (𝐔).signature) [])) + dob =
          j + (1 + Expr.arity (Expr.id (S := (𝐔).signature) [])) + 1 + dob := by
        omega
      rw [e1]
      exact h2
  have hχM : Expr.IdOnly ((𝐔).toMirrors (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X)
      (concreteCat X) (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c
        (i + (4 + Expr.arity (Expr.id (S := (𝐔).signature) []) + Expr.arity (bandCupE (𝐫𝐜) Y)) + dob)) chiE)) :=
    idOnly_mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ (idOnly_dropReads _ _ hχI)
  have hB : bandIn ((𝐔).toMirrors (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X)
      (concreteCat X) (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c
        (i + (2 + Expr.arity (Expr.id (S := (𝐔).signature) [])) + dob)) (bandCupE (𝐫𝐜) Y)))
      (Expr.tensor (idsE (𝐋𝐰 Y)) (idsE (𝐑𝐝 Y))) (idsE (𝐋𝐰 Y)) (idsE (𝐑𝐝 Y))
      ((𝐔).toMirrors (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
        (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c
          (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + dob)) ed))
      (bandW_eq (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Y) =
      (𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Y
        (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
          (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c
            (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + dob)) ed)) := by
    refine (congrArg (fun C => bandIn C (Expr.tensor (idsE (𝐋𝐰 Y)) (idsE (𝐑𝐝 Y))) (idsE (𝐋𝐰 Y)) (idsE (𝐑𝐝 Y)) _
      (bandW_eq (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Y)) hcupM).trans ?_
    exact (toMirrors_plusBandX X (routeTyping X) (concExtra X) Y _).symm
  refine ⟨vd, ed, pd, chiE, h₁, dlab, dW, dob, hD, hχI, hdv.2, hl, ?_⟩
  intro z ℓ hz hdom
  have hc0 := plusDiscAt_drop_consistent_routeDom (hE := t.hE) (hid r₀ t) hdom hdv.2
    (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
      (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c (i + dob))
  rw [← hl] at hc0
  have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ _ _ _ _ h₁) _ _
    (labelsToMirrors_dropLab_wrapYE_heq X _ _ _ _ _ h₁ (dlab z)) _ hc0
  have hU := unitL_wrapYE_nilChi (T := 𝐓𝐋𝐔) (mat := 𝐦𝐌) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫)
    (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X)) k.2.2.1 _ _ hχM _ h₁
    (bandW_eq (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Y)
    (plusCrossLabM X (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
      (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c (i + dob)) (Expr.id []) (bandCupE (𝐫𝐜) Y)
      chiE ed h₁ (dlab z)) hc1
  refine ⟨labEq hB (nilChiLab 𝐥𝐰 𝐓𝐋𝐔 𝐦𝐌 𝐀 _ _ _ h₁ (bandW_eq (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Y)
    (plusCrossLabM X (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
      (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c (i + dob)) (Expr.id []) (bandCupE (𝐫𝐜) Y)
      chiE ed h₁ (dlab z))), ?_, consistent_labEq k.2.2.1 hB _ hU.2, ?_⟩
  · rw [hval z ℓ hz]
    refine (stationRow_congr_heq (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
      (toMirrors_dropReads_wrapYE X _ _ _ _ _ h₁) (labelsToMirrors_dropLab_wrapYE_heq X _ _ _ _ _ h₁ _) rfl
      (frontOfNums_letters _ _) (frontOfNums_letters _ _) k.2.2.2).trans ?_
    refine (stationRow_eq_of_heq_unitL (𝐌𝐋) k.2.2.1 rfl _ _ _ _ (heq_of_eq hU.1) _ _ k.2.2.2).trans ?_
    exact stationRow_labEq k.2.2.1 hB _ _ _ _
  · have h2 := toMirrors_plusBandX X (routeTyping X) (concExtra X) Y
      (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
        (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c
          (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + dob)) ed)
    have h3 := labEq_labEq (R' := 𝐓𝐃) (readers := 𝐫𝐝) hB h2 (nilChiLab 𝐥𝐰 𝐓𝐋𝐔 𝐦𝐌 𝐀 _ _ _ h₁
      (bandW_eq (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Y)
      (plusCrossLabM X (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
        (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c (i + dob)) (Expr.id []) (bandCupE (𝐫𝐜) Y)
        chiE ed h₁ (dlab z)))
    refine (congrArg (fun (m : Expr.Labels 𝐏 (𝐫𝐝) (bandX (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x))
        (fun x => (𝐔).toMirrors (𝐫𝐜 x)) Y ((𝐔).toMirrors (dropReads (fun i => plusColourCoords X (routeTyping X)
          (concExtra X) (concreteCat X) (Record.program r₀) ((concreteCat X).plusProgram r₀.program) c
            (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + dob)) ed)))) =>
        (castSourceLabInv (bandW_eq (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Y) _ m.2.2).2.2.2.2.2.1)
      h3).trans ?_
    exact (bandIn_inner_labEq hcupM _ _ _ _ _ (hB.trans h2) _).trans (nilChiLab_inner _ _ _ _ _ _)

set_option maxHeartbeats 16000000 in
/-- **The value of the key of the wrapped disc of a wrap with identity sides, as the factor of the band** (Lemma 14.51
along the band `Y`): with the data of `plusKeyDiscSumOn_rotNil_val`, the key of `da` at the position followed by
`wrapSteps`, at any lift `ς` and station `c₂`, whose front has the numbers `tX`, has the value of the wrapped disc with
its readers at the colour turns past its coordinate replaced, read with mirrors, at the labels of the wrapped disc read
off the labels `μ` of the band. -/
theorem plusKeyDiscSumOn_rotNil_inner_val {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Y : List Letter}
    {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd} {pd : List ℕ}
    {chiE : Expr (𝐔).signature ([] ++ (𝐋𝐰 Y)) ((𝐋𝐰 Y) ++ [])}
    {h₁ : ([] ++ (𝐋𝐰 Y)) ++ (𝐑𝐝 Y) = [] ++ bandCupW (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Y}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) ((𝐘𝐍 Y) chiE ed h₁)} {W : List (Fin (𝐔).letters)} {o : ℕ}
    (hD : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd))
    (hdisc : DiscAt (𝐓𝐋𝐔).σ ((𝐘𝐍 Y) chiE ed h₁) lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o
      (leftLift (𝐓𝐋𝐔).σ W 1))
    (ς : Equiv.Perm 𝐕) (c₂ : Fin (𝐌).blocks) {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (tX : TSel (𝐫𝐝)) (htX : tX.letters = vd)
    (hfront : frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, ς, c₂) z) = tX)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Y
      (dropReads (fun i => (𝐜𝐪 r₀) (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + o)) ed))))
    (hμ : plusBandInner Y (dropReads (fun i => (𝐜𝐪 r₀)
        (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + o)) ed) μ =
      wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE ed h₁ (lab z))) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t (da, k.2.1 ++ wrapSteps, ς, c₂) (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ς
        ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀)
          (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + o)) ed))
        (plusBandInner Y (dropReads (fun i => (𝐜𝐪 r₀)
          (i + cbOffD X (Rd := 𝐑𝐝 Y) (Expr.id []) (bandCupE (𝐫𝐜) Y) chiE + o)) ed) μ) tX htX c₂ := by
  rw [hμ]
  exact plusKeyDiscSumOn_cross_inner_val X hid frZ dfl (words := words) hD hdisc ς c₂ hz tX htX hfront

end SymPlGH.Paper.Section14Record
