module

public import SymPlGH.Paper.Section14PlusWrapBandHwOn
public import SymPlGH.Paper.Section14WrapCrossBandLabels
public import SymPlGH.Paper.Section14PlusWrapCrossBandExpand
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInnerKeyOn

/-!
# The value of the key of a crossing wrap by a string, at a closed text (proof of Lemma 14.36, Rule 2)

At a key whose disc is a crossing wrap `.wrap p Y χ da` by a string `Y` of listed letters with listed duals, the
expression of the key is the expansion `wrapYE` of the wrap (`plusCross_expand`). With the colour summands summed, the
value of the key at the labels a tuple names is the station row of the expansion of the parts with their readers at the
colour turns replaced and read with mirrors, at the labels mapped part by part (`plusKeyDiscSumOn_cross_val`).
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
  ws (c)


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
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)



/-- An expression equal to another with heterogeneously equal labels is consistent when the other is. -/
theorem plus_consistent_eq_heq {u v : List (Fin (𝐔).letters)} {e e' : Expr (𝐔).withMirrors.signature u v}
    (h : e = e') (l : Expr.Labels 𝐏 (𝐫𝐝) e) (l' : Expr.Labels 𝐏 (𝐫𝐝) e') (hl : HEq l l') (ρ : Equiv.Perm 𝐕)
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ e l) :
    (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ e' l' := by
  subst h
  cases hl
  exact hc

/-- The labels of equal expressions read along a map of coupon types are heterogeneously equal at heterogeneously
equal labels. -/
theorem labelsToMirrors_heq_of {u v : List (Fin (𝐔).letters)} {e e' : Expr (𝐔).signature u v} (h : e = e')
    (l : Expr.Labels 𝐏 (𝐫𝐝) e) (l' : Expr.Labels 𝐏 (𝐫𝐝) e') (hl : HEq l l') :
    HEq ((𝐔).labelsToMirrors e l) ((𝐔).labelsToMirrors e' l') := by
  subst h
  cases hl
  rfl

/-- The expression of a crossing wrap with its readers at `Q` replaced and read with mirrors. -/
abbrev plusCrossEM {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (Q : ℕ → Bool)
    (eP : Expr (𝐔).signature wP wP') (cupE : Expr (𝐔).signature [] Cw)
    (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)) (ed : Expr (𝐔).signature up vd)
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) : Expr (𝐔).withMirrors.signature (wP ++ []) (Lw ++ (vd ++ Rd)) :=
  wrapYE ((𝐔).toMirrors (dropReads (fun i => Q (i + 2)) eP))
    ((𝐔).toMirrors (dropReads (fun i => Q (i + (2 + Expr.arity eP))) cupE)) (idsE Lw) (idsE Rd)
    ((𝐔).toMirrors (dropReads (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE))
    ((𝐔).toMirrors (dropReads (fun i => Q (i + (6 + Expr.arity eP + Expr.arity cupE + Expr.arity chiE +
      Expr.arity (idsE (S := (𝐔).signature) Rd) + Expr.arity (idsE (S := (𝐔).signature) Lw)))) ed)) h₁

/-- The labels of the expression of a crossing wrap with its readers at `Q` replaced and read with mirrors. -/
abbrev plusCrossLabM {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (Q : ℕ → Bool)
    (eP : Expr (𝐔).signature wP wP') (cupE : Expr (𝐔).signature [] Cw)
    (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)) (ed : Expr (𝐔).signature up vd)
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)) :
    Expr.Labels 𝐏 (𝐫𝐝) (plusCrossEM X Q eP cupE chiE ed h₁) :=
  wrapYEMap ((𝐔).labelsToMirrors _) ((𝐔).labelsToMirrors _) ((𝐔).labelsToMirrors _)
    (idsLabCast (𝐔).withMirrors.signature Rd) (idsLabCast (𝐔).withMirrors.signature Lw) ((𝐔).labelsToMirrors _)
    (wrapYEMap (IL₂ := idsE Lw) (IR₂ := idsE Rd) (dropLab (fun i => Q (i + 2)) eP)
      (dropLab (fun i => Q (i + (2 + Expr.arity eP))) cupE)
      (dropLab (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE) id id
      (dropLab (fun i => Q (i + (6 + Expr.arity eP + Expr.arity cupE + Expr.arity chiE +
        Expr.arity (idsE (S := (𝐔).signature) Rd) + Expr.arity (idsE (S := (𝐔).signature) Lw)))) ed) μ)

/-- **The expansion of a crossing wrap with its readers replaced and read with mirrors** is that of its parts. -/
theorem toMirrors_dropReads_wrapYE {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (Q : ℕ → Bool)
    (eP : Expr (𝐔).signature wP wP') (cupE : Expr (𝐔).signature [] Cw)
    (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)) (ed : Expr (𝐔).signature up vd)
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) :
    (𝐔).toMirrors (dropReads Q (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)) =
      plusCrossEM X Q eP cupE chiE ed h₁ := by
  rw [dropReads_wrapYE]
  exact mapSig_wrapYE _ _ _ _ _ _ _ _

set_option maxHeartbeats 4000000 in
/-- **The labels of the expansion of a crossing wrap with its readers replaced and read with mirrors** are those
mapped part by part. -/
theorem labelsToMirrors_dropLab_wrapYE_heq {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (Q : ℕ → Bool)
    (eP : Expr (𝐔).signature wP wP') (cupE : Expr (𝐔).signature [] Cw)
    (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)) (ed : Expr (𝐔).signature up vd)
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)) :
    HEq ((𝐔).labelsToMirrors _ (dropLab Q (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) μ))
      (plusCrossLabM X Q eP cupE chiE ed h₁ μ) := by
  refine (labelsToMirrors_heq_of X (dropReads_wrapYE Q eP cupE chiE ed h₁) _ _
    (dropLab_wrapYE_heq_of Q eP cupE chiE ed h₁ _ _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
      (fun _ => HEq.rfl) μ)).trans ?_
  exact labelsMap_wrapYE_heq (R := 𝐔) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (dropReads (fun i => Q (i + 2)) eP) (dropReads (fun i => Q (i + (2 + Expr.arity eP))) cupE)
    (dropReads (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE)
    (dropReads (fun i => Q (i + (6 + Expr.arity eP + Expr.arity cupE + Expr.arity chiE +
        Expr.arity (idsE (S := (𝐔).signature) Rd) + Expr.arity (idsE (S := (𝐔).signature) Lw)))) ed) h₁ _

/-- The identity of the port of a crossing wrap with its readers at `Q` replaced, read with mirrors. -/
abbrev cbPartP {wP wP' : List (Fin (𝐔).letters)} (Q : ℕ → Bool) (eP : Expr (𝐔).signature wP wP') :
    Expr (𝐔).withMirrors.signature wP wP' :=
  (𝐔).toMirrors (dropReads (fun i => Q (i + 2)) eP)

/-- The cups of the string of a crossing wrap with their readers at `Q` replaced, read with mirrors. -/
abbrev cbPartC {wP wP' Cw : List (Fin (𝐔).letters)} (Q : ℕ → Bool) (eP : Expr (𝐔).signature wP wP')
    (cupE : Expr (𝐔).signature [] Cw) : Expr (𝐔).withMirrors.signature [] Cw :=
  (𝐔).toMirrors (dropReads (fun i => Q (i + (2 + Expr.arity eP))) cupE)

/-- The crossings of a crossing wrap with their readers at `Q` replaced, read with mirrors. -/
abbrev cbPartX {wP wP' Lw Cw up : List (Fin (𝐔).letters)} (Q : ℕ → Bool) (eP : Expr (𝐔).signature wP wP')
    (cupE : Expr (𝐔).signature [] Cw) (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)) :
    Expr (𝐔).withMirrors.signature (wP' ++ Lw) (Lw ++ up) :=
  (𝐔).toMirrors (dropReads (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE)

/-- The offset of the wrapped disc in the expansion of a crossing wrap. -/
abbrev cbOffD {wP wP' Lw Rd Cw up : List (Fin (𝐔).letters)} (eP : Expr (𝐔).signature wP wP')
    (cupE : Expr (𝐔).signature [] Cw) (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)) : ℕ :=
  6 + Expr.arity eP + Expr.arity cupE + Expr.arity chiE + Expr.arity (idsE (S := (𝐔).signature) Rd) +
    Expr.arity (idsE (S := (𝐔).signature) Lw)

/-- The wrapped disc of a crossing wrap with its readers at `Q` replaced, read with mirrors. -/
abbrev cbPartD {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (Q : ℕ → Bool) (eP : Expr (𝐔).signature wP wP')
    (cupE : Expr (𝐔).signature [] Cw) (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up))
    (ed : Expr (𝐔).signature up vd) : Expr (𝐔).withMirrors.signature up vd :=
  (𝐔).toMirrors (dropReads (fun i => Q (i + cbOffD X (Rd := Rd) eP cupE chiE)) ed)

/-- The regrouped output word of the gate of a crossing wrap by a string `x :: Xs`. -/
theorem cbBand_hQ (x : Letter) (Xs : List Letter) (up : List (Fin (𝐔).letters)) :
    (bandLeftW (𝐥𝐨) (x :: Xs) ++ up) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) =
      [𝐥𝐨 x] ++ ((bandLeftW (𝐥𝐨) Xs ++ (up ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs)) ++
        [𝐥𝐨 (dualLetter x)]) := by
  simp [bandLeftW, bandRightW, List.append_assoc]

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a crossing wrap by a string as a station row of the expansion of its parts, at a closed
text** (Lemma 14.51, in Rule 2 of the proof of Lemma 14.36): at a key whose disc is `.wrap p Y χ da` with `Y` a string
of listed letters with listed duals, the key's expansion is `wrapYE eP cupE` with the identities of `Y` and its dual,
the crossings `chiE` and the expansion `ed` of `da`, standing with labels `lab` at the position of the key at the
coordinate `o`; at the labels a tuple names the value of the key is the station row of `plusCrossEM` (the parts with
their readers at the colour turns replaced, read with mirrors) at the labels `plusCrossLabM`. -/
theorem plusKeyDiscSumOn_cross_val {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Y : List Letter}
    (hk : k.1 = .wrap p Y chi da)
    (hY : ∀ a ∈ Y, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) :
    ∃ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw) (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) Y) (bandLeftW (𝐥𝐨) Y ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) Y) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝)
        (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) Y)) (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y)) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) ∧
        (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) ∧
        CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
            some (⟨_, _, eP⟩, []) ∧
        CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Y)) =
            some (⟨_, _, cupE⟩, []) ∧
        DiscAt (𝐓𝐋𝐔).σ
          (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) Y)) (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y)) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) ∧
        (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
            (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ =
          stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
            (plusCrossEM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁)
            (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))
            (frontOfNums (bandLeftW (𝐥𝐨) Y ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y)) (frZ r₀ t k z))
            (frontOfNums_letters _ _) k.2.2.2 := by
  have hd := hex.choose_spec
  have he := hd.1
  change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
    (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) = _ at he
  rw [hk] at he
  subst hws
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, hD, hP, hC, hχ, hE⟩ :=
    plusCross_expand X (routeTyping X) (concExtra X) (concreteCat X) r₀.program p Y chi hY da he
  rw [plusKeyDiscSumOn_val_of X hid frZ dfl _ hex hz]
  generalize hex.choose = d at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  simp only at hE
  cases hE
  obtain ⟨pP, hP⟩ := hP
  obtain ⟨pC, hC⟩ := hC
  have hP0 := expandVars_idPorts_vars (concreteCat X) _ _ _ hP
  have hC0 := expandVars_cupPorts_vars (concreteCat X) _ _ _ hC
  subst hP0 hC0
  refine ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, dlab, dW, dob, hD, hχ, hP, hC, hd.2, ?_⟩
  exact stationRow_congr_heq (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
    (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _)
    rfl _ _ k.2.2.2

set_option maxHeartbeats 32000000 in
/-- **(14.wrap) at the key of a crossing wrap by a string, at a closed text** (Lemma 14.51 along the string and the
identity (14.wrap) of the proof of Lemma 14.36): at a key of the list of the fold of `Δ` whose disc is the crossing wrap
`.wrap p (x :: Xs) χ da` by a string of listed letters with listed duals, at a tuple of `Inv` naming the labels `ℓ`,
when at the data of the key (`hW`) the gate of the expansion covers the readers of its output reading the outer letter
at its number moved back, the inner letters at their numbers (`CrossMidQ` at the positions `oL`, `oR`) and the dual
letter at its number, the matchings of the right letters are defined along the way, and the value of the key `Ki` is the
station row of the wrapped disc at the lift past the right letters and the station reached through their matchings,
the value of the key does not vanish exactly when that of `Ki` does not. -/
theorem plusKeyDiscSumOn_crossBand_ne_zero_iff {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs))
    (hY : ∀ a ∈ x :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    {z : t.Tuple} (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (Ki : PlusKeyDiscZOn X r₀ t words)
    (hW : ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) (bandLeftW (𝐥𝐨) (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) →
      (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨_, _, eP⟩, []) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs))) =
        some (⟨_, _, cupE⟩, []) →
      PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs) →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      ∃ (mid Lt Ut : List (Fin (𝐓𝐃).letters)) (oL oR : ℕ → Option ℕ),
        mid.length = Xs.length + (up.length + Xs.length) ∧ Lt.length = Xs.length ∧ Ut.length = up.length ∧
        WrapYGateRange (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) k.2.2.1 x Xs
          (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
          (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE) (cbPartD X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
          h₁ (cbBand_hQ X x Xs up) (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))
          (frZ r₀ t k z 0 (𝐥𝐨 x))
          (frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - 0)) (𝐥𝐨 (dualLetter x)))
          (CrossMidQ mid ((𝐓𝐃).appendPosO Lt oL ((𝐓𝐃).appendPosO Ut (fun _ => none) oR))) ∧
        (∀ k' < Xs.length, oL k' = none ∨ oL k' = some ((bandLeftMoved (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐥𝐨)
          (fun x => 𝐥𝐨 (dualLetter x)) (Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))) vd Xs
          (frontOfNums (bandLeftW (𝐥𝐨) Xs) (fun m => frZ r₀ t k z (m + 1)))
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1)))
          (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1)).pos k')) ∧
        (∀ k' < Xs.length, oR k' = none ∨ oR k' = some (TSel.pos
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1))).reverse k')) ∧
        BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1
          k.2.2.2 ∧
        Ki.val ℓ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
          (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1)
          (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))
          (frontOfNums vd (fun m => frZ r₀ t k z (m + (x :: Xs).length))) (frontOfNums_letters _ _)
          (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))))
            k.2.2.1 k.2.2.2)) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔ Ki.val ℓ ≠ 0 := by
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, lab, W, o, hD, hχ, hP, hC, hdisc, hval⟩ :=
    plusKeyDiscSumOn_cross_val X hid frZ dfl (words := words) hws hex hk hY hz
  obtain ⟨mid, Lt, Ut, oL, oR, hmid, hLt, hUt, hgate, hoL, hoR, hch, hinner⟩ :=
    hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hshape hdisc
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent (hE := t.hE) (hid r₀ t) (words := words) hinv hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) _ _
    (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _) _ hc0
  have hword := frontOfNums_band (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) vd (frZ r₀ t k z)
  have hlet : ∀ a ∈ (bandFront (frontOfNums (bandLeftW (𝐥𝐨) (x :: Xs)) (frZ r₀ t k z))
      (frontOfNums vd (fun m => frZ r₀ t k z (m + (x :: Xs).length)))
      (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))))).letters,
      (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    intro a ha
    rw [← hword, frontOfNums_letters] at ha
    exact hofront a ha
  have hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bandFront (frontOfNums (bandLeftW (𝐥𝐨) (x :: Xs)) (frZ r₀ t k z))
      (frontOfNums vd (fun m => frZ r₀ t k z (m + (x :: Xs).length)))
      (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))))
      (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐥𝐨) (x :: Xs) ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)))
        k.2.2.1), (𝐌).isLine y.1 := by
    intro y hy
    obtain ⟨l, a, ha, heq⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
    rw [heq]
    exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l a (hlet a ha)
  rw [hval, hinner]
  refine Iff.trans (Eq.to_iff (congrArg (· ≠ 0)
    (plus_stationRow_tw X _ _ hword _ (by rw [← hword]; exact frontOfNums_letters _ _) _ _))) ?_
  exact stationRow_wrapYE_ne_zero_iff_pos (ML := 𝐌𝐋) (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X))
    (plusTD_twistsReaders X (routeTyping X) (concExtra X) (routePerm X) (𝐫𝐝) (𝐡𝐫))
    (plusML_row X (routeTyping X) (concExtra X)) k.2.2.1 x Xs _ _ _ _ h₁ (cbBand_hQ X x Xs up) _ hc1
    _ _ _ _ (frontOfNums_letters _ _) (frontOfNums_letters _ _) _ (frontOfNums_letters _ _) k.2.2.2 hl hch
    mid Lt Ut hmid hLt hUt oL oR hoL hoR hgate _

set_option maxHeartbeats 8000000 in
/-- **The value of the key of the disc inside a crossing wrap by a string, at a closed text** (Lemma 14.51, in Rule 2
of the proof of Lemma 14.36): when the expansion `wrapYE` of the wrap round the expansion `ed` of `da` stands with
labels `lab` at the position of the key `k` at the coordinate `o`, the key of `da` at the position followed by
`wrapSteps`, at any lift `ς` and station `c₂`, whose front has the numbers `tX`, has the value of the wrapped disc with
its readers at the colour turns replaced and read with mirrors (`cbPartD`) at the labels of the wrapped disc read off
the labels of the expansion mapped part by part (`wrapYInner (plusCrossLabM …)`). -/
theorem plusKeyDiscSumOn_cross_inner_val {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} {eP : Expr (𝐔).signature wP wP'}
    {cupE : Expr (𝐔).signature [] Cw} {chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)}
    {ed : Expr (𝐔).signature up vd} {pd : List ℕ} {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)}
    {W : List (Fin (𝐔).letters)} {o : ℕ}
    (hD : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd))
    (hdisc : DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) lab 1 t.E
      (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1))
    (ς : Equiv.Perm 𝐕) (c₂ : Fin (𝐌).blocks)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (tX : TSel (𝐫𝐝)) (htX : tX.letters = vd)
    (hfront : frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, ς, c₂) z) = tX) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t (da, k.2.1 ++ wrapSteps, ς, c₂) (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ς
        (cbPartD X (Rd := Rd) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
        (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))) tX htX c₂ := by
  let d : PlusDiscAtDataOn X r₀ t :=
    ⟨up, vd, ed, pd, ([] ++ Rd) ++ W,
      (0 + 1 + (1 + Expr.arity (idsE (S := (𝐔).signature) Lw)) +
        (1 + Expr.arity (Expr.tensor chiE (idsE (S := (𝐔).signature) Rd))) + (1 + Expr.arity (Expr.tensor eP cupE))) + o,
      fun z => wrapYInner (lab z)⟩
  have hd : d.Valid (hid r₀ t) (da, k.2.1 ++ wrapSteps, ς, c₂) := by
    refine ⟨hD, ?_⟩
    have h := (wrapYInnerAt (R := 𝐓𝐃) (𝐓𝐋𝐔).σ eP cupE (idsE Lw) (idsE Rd) chiE ed h₁ lab
      (leftLift (𝐓𝐋𝐔).σ W 1)).trans hdisc
    rw [h.lift] at h
    exact h
  rw [plusKeyDiscSum_val_at_on X hid frZ dfl _ d hd hz]
  have hin : wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)) =
      (𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + cbOffD X (Rd := Rd) eP cupE chiE + o)) ed
        (wrapYInner (lab z))) := by
    exact (wrapYInner_wrapYEMap _ _ _ _ _ _ _).trans (congrArg _ (wrapYInner_wrapYEMap _ _ _ _ _ _ _))
  rw [hin]
  have hc : (fun i => (𝐜𝐪 r₀) (i + cbOffD X (Rd := Rd) eP cupE chiE + o)) = fun i => (𝐜𝐪 r₀) (i + d.o) := by
    funext i
    congr 1
    simp only [d, cbOffD, Expr.arity]
    omega
  refine (stationRow_front_congr X _ _ hfront _ htX c₂).trans ?_
  show _ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ς
    ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + cbOffD X (Rd := Rd) eP cupE chiE + o)) ed))
    ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + cbOffD X (Rd := Rd) eP cupE chiE + o)) ed
      (wrapYInner (lab z)))) tX htX c₂
  rw [hc]
  rfl

set_option maxHeartbeats 32000000 in
/-- **(14.wrap) at the key of a crossing wrap by a string against the key of the wrapped disc, at a closed text**
(Lemma 14.51 along the string and the identity (14.wrap) of the proof of Lemma 14.36): under the hypotheses of
`plusKeyDiscSumOn_crossBand_ne_zero_iff`, the right lift and the station past the right letters being `ς'` and `c'`
and the numbers of the front of the key of `da` those of the key between the left and the right letters, the value of
the key does not vanish exactly when the value of the key of `da` at the position followed by `wrapSteps`, `ς'` and
`c'` does not. -/
theorem plusKeyDiscSumOn_crossBand_inner_ne_zero_iff {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs))
    (hY : ∀ a ∈ x :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    {z : t.Tuple} (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (ς' : Equiv.Perm 𝐕) (c' : Fin (𝐌).blocks)
    (hW : ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) (bandLeftW (𝐥𝐨) (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) →
      (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨_, _, eP⟩, []) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs))) =
        some (⟨_, _, cupE⟩, []) →
      PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs) →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      ∃ (mid Lt Ut : List (Fin (𝐓𝐃).letters)) (oL oR : ℕ → Option ℕ),
        mid.length = Xs.length + (up.length + Xs.length) ∧ Lt.length = Xs.length ∧ Ut.length = up.length ∧
        WrapYGateRange (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) k.2.2.1 x Xs
          (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
          (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE) (cbPartD X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
          h₁ (cbBand_hQ X x Xs up) (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))
          (frZ r₀ t k z 0 (𝐥𝐨 x))
          (frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - 0)) (𝐥𝐨 (dualLetter x)))
          (CrossMidQ mid ((𝐓𝐃).appendPosO Lt oL ((𝐓𝐃).appendPosO Ut (fun _ => none) oR))) ∧
        (∀ k' < Xs.length, oL k' = none ∨ oL k' = some ((bandLeftMoved (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐥𝐨)
          (fun x => 𝐥𝐨 (dualLetter x)) (Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))) vd Xs
          (frontOfNums (bandLeftW (𝐥𝐨) Xs) (fun m => frZ r₀ t k z (m + 1)))
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1)))
          (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1)).pos k')) ∧
        (∀ k' < Xs.length, oR k' = none ∨ oR k' = some (TSel.pos
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1))).reverse k')) ∧
        BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1
          k.2.2.2 ∧
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1 = ς' ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))))
          k.2.2.1 k.2.2.2 = c' ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, ς', c') z) =
          frontOfNums vd (fun m => frZ r₀ t k z (m + (x :: Xs).length))) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t (da, k.2.1 ++ wrapSteps, ς', c') (words := words)).val ℓ ≠ 0 :=
  plusKeyDiscSumOn_crossBand_ne_zero_iff X hid frZ dfl hws h hv hd hR hmem hfold hex hk hshape hY hinv hz _
    (fun wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc => by
      obtain ⟨mid, Lt, Ut, oL, oR, hmid, hLt, hUt, hgate, hoL, hoR, hch, hς, hc, hf⟩ :=
        hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc
      refine ⟨mid, Lt, Ut, oL, oR, hmid, hLt, hUt, hgate, hoL, hoR, hch, ?_⟩
      subst hς hc
      exact plusKeyDiscSumOn_cross_inner_val X hid frZ dfl (words := words) hD hdisc _ _ hz _ _ hf)

set_option maxHeartbeats 32000000 in
/-- **(14.wrap) for the values of a crossing wrap by a string and of the wrapped disc at the pairs, at a closed text**
(the hypothesis `hw` of `rule2Pieces_union_of_wrap` at a crossing wrap by a string): at a tuple of `Inv`, under the
hypotheses of `plusKeyDiscSumOn_crossBand_inner_ne_zero_iff`, the value of the wrap at its station does not vanish
exactly when the value of the wrapped disc does not at the pair `(ς', c')`. -/
theorem plusWrapValSOn_crossBand_ne_zero_iff {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs))
    (hY : ∀ a ∈ x :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    {z : t.Tuple} (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    (ς' : Equiv.Perm 𝐕) (c' : Fin (𝐌).blocks)
    (hW : ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) (bandLeftW (𝐥𝐨) (x :: Xs) ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) →
      (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨_, _, eP⟩, []) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs))) =
        some (⟨_, _, cupE⟩, []) →
      PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs) →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      ∃ (mid Lt Ut : List (Fin (𝐓𝐃).letters)) (oL oR : ℕ → Option ℕ),
        mid.length = Xs.length + (up.length + Xs.length) ∧ Lt.length = Xs.length ∧ Ut.length = up.length ∧
        WrapYGateRange (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) k.2.2.1 x Xs
          (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
          (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE) (cbPartD X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed)
          h₁ (cbBand_hQ X x Xs up) (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z))
          (frZ r₀ t k z 0 (𝐥𝐨 x))
          (frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - 0)) (𝐥𝐨 (dualLetter x)))
          (CrossMidQ mid ((𝐓𝐃).appendPosO Lt oL ((𝐓𝐃).appendPosO Ut (fun _ => none) oR))) ∧
        (∀ k' < Xs.length, oL k' = none ∨ oL k' = some ((bandLeftMoved (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐥𝐨)
          (fun x => 𝐥𝐨 (dualLetter x)) (Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))) vd Xs
          (frontOfNums (bandLeftW (𝐥𝐨) Xs) (fun m => frZ r₀ t k z (m + 1)))
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1)))
          (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] k.2.2.1)).pos k')) ∧
        (∀ k' < Xs.length, oR k' = none ∨ oR k' = some (TSel.pos
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x)) (fun m => (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))) (m + 1))).reverse k')) ∧
        BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1
          k.2.2.2 ∧
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)))) k.2.2.1 = ς' ∧
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x)) (fun m => frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))))
          k.2.2.1 k.2.2.2 = c' ∧
        frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps, ς', c') z) =
          frontOfNums vd (fun m => frZ r₀ t k z (m + (x :: Xs).length))) :
    plusWrapValSOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k.1 k.2.1 k.2.2.1 z k.2.2 (words := words) ≠ 0 ↔
      plusWrapValSOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t da (k.2.1 ++ wrapSteps) ς' z (ς', c') (words := words) ≠ 0 := by
  have hkey := fun ℓ (hzl : plusLab ws t.hE z = some ℓ) =>
    plusKeyDiscSumOn_crossBand_inner_ne_zero_iff X hid frZ dfl hws h hv hd hR hmem hfold hex hk hshape hY hinv hzl
      ς' c' hW
  clear hW hex hmem hfold hk hshape
  obtain ⟨δk, pk, ρk, ck⟩ := k
  dsimp only at hkey ⊢
  rcases hzl : plusLab ws t.hE z with _ | ℓ
  · have h0 : ∀ (δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
        (p : List Step) (ς : Equiv.Perm 𝐕) (b : Fin (𝐌).blocks),
        plusWrapValSOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
          (concreteCat X) (Record.program r₀) ws c) r₀ t δ p ς z (ς, b) (words := words) = 0 := by
      intro δ p ς b
      unfold plusWrapValSOn plusWrapValOn
      rw [ite_eq_left rfl, ite_eq_left hinv, hzl]
      rfl
    rw [h0, h0]
  · rw [plusWrapValS_val_at_on X hid frZ dfl _ δk pk ρk ck hinv hzl,
      plusWrapValS_val_at_on X hid frZ dfl _ da _ _ c' hinv hzl]
    exact hkey ℓ hzl

set_option maxHeartbeats 32000000 in
/-- **(14.wrap) at the key of a crossing wrap by the empty string, at a closed text** (Lemma 14.51 with no letter and
the identity (14.wrap) of the proof of Lemma 14.36): at a key of the list of the fold of `Δ` whose disc is the crossing
wrap `.wrap p [] χ da` by the empty string (the port of the empty string of a rotation), at a tuple of `Inv` naming the
labels `ℓ`, when at the data of the key (`hW`) the gate of the expansion covers every row (`WrapYGateRange0`) and the
value of the key `Ki` is the station row of the wrapped disc at the same lift and station, the value of the key does
not vanish exactly when that of `Ki` does not. -/
theorem plusKeyDiscSumOn_crossNil_ne_zero_iff {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : k.1 = .wrap p [] chi da) (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi [])
    {z : t.Tuple} (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (Ki : PlusKeyDiscZOn X r₀ t words)
    (hW : ∀ (wP wP' Cw up vd : List (Fin (𝐔).letters)) (eP : Expr (𝐔).signature wP wP')
      (cupE : Expr (𝐔).signature [] Cw)
      (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) []) (bandLeftW (𝐥𝐨) [] ++ up))
      (ed : Expr (𝐔).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (𝐥𝐨) []) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [] = wP' ++ Cw)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) []))
        (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])) chiE ed h₁))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd) →
      (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ)) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨_, _, eP⟩, []) →
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program [])) =
        some (⟨_, _, cupE⟩, []) →
      PlusCrossChiShape (concreteCat X) r₀.program p chi [] →
      DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) []))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])) chiE ed h₁)
          lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      WrapYGateRange0 (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) k.2.2.1
          (cbPartP X (fun i => (𝐜𝐪 r₀) (i + o)) eP) (cbPartC X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE)
          (cbPartX X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE) (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) h₁ (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)) ∧
        Ki.val ℓ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []) (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed) (wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o)) eP cupE chiE ed h₁ (lab z)))
          (frontOfNums vd (frZ r₀ t k z)) (frontOfNums_letters _ _) k.2.2.2) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔ Ki.val ℓ ≠ 0 := by
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, lab, W, o, hD, hχ, hP, hC, hdisc, hval⟩ :=
    plusKeyDiscSumOn_cross_val X hid frZ dfl (words := words) hws hex hk (by simp) hz
  obtain ⟨hgate, hinner⟩ := hW wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hshape hdisc
  obtain ⟨hρ, -⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent (hE := t.hE) (hid r₀ t) (words := words) hinv hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) _ _
    (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _) _ hc0
  have hf : frontOfNums (bandLeftW (𝐥𝐨) [] ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []))
      (frZ r₀ t k z) = frontOfNums vd (frZ r₀ t k z) := by
    simp [bandLeftW, bandRightW]
  rw [hval, hinner]
  refine Iff.trans ?_ (Iff.of_eq (congrArg (· ≠ 0) (plus_stationRow_tw X _ _ hf
    (by rw [hf]; exact frontOfNums_letters _ _) (frontOfNums_letters _ _) _ _)))
  exact stationRow_wrapYE_nil_ne_zero_iff (ML := 𝐌𝐋) (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X)) k.2.2.1 _ _ _ _ h₁ _ hc1 hgate _ _
    (by rw [frontOfNums_letters]; simp [bandLeftW, bandRightW]) k.2.2.2

end SymPlGH.Paper.Section14Record
