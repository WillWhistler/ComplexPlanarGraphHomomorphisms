module

public import SymPlGH.Paper.Section14PlusDiscC1DropFill
public import SymPlGH.Paper.Section14PlusDiscC1KeyFactsPlus
public import SymPlGH.Paper.Section14PlusDiscC1LegNums
public import SymPlGH.Paper.Section14PlusWrapGateNames
public import SymPlGH.Paper.Section14PlusKeyFrontVars
public import SymPlGH.Paper.Section14PlusColourKey
public import SymPlGH.Paper.Section14PlusDiscC1KeyVal
public import SymPlGH.Paper.Section14PlusDiscC1CondFactor

/-!
# The local data of a key of Rule 1 read off the codes and the names at their coordinates (proof of Lemma 14.36)

The labels of a disc standing in the closed expression are the completion of the prescription of the root at its
coordinates (`DiscAt.fillL`): the codes of the text at the variables, the names of the runs at the hidden readers. With
the readers at the colour turns replaced by identities the slots of the replaced readers are not read
(`dropLab_fillL_congr`), in the signature with mirrors too (`dropLab_labelsMap_congr`). So the local data of a key of
Rule 1 (the labels of its local tensor, its legs and its last leg) agree at two tuples of `Inv` with the same codes at
the variables of the local tensor, the same names at its hidden readers that are not replaced and the same
prescription at the front variables, and they are functions of any label that separates such tuples
(`c1DecodeHyp_plus`, the fact `C1DecodeHyp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

/-! ## Replaced readers in the signature with mirrors -/

section Mirrors

variable {n : ℕ} {S S' : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
  (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

/-- **Labels with the same readers replaced have the same readers replaced after a map of the coupons.** -/
theorem dropLab_labelsMap_congr : ∀ (P : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ ℓ' : Expr.Labels G readers e), dropLab P e ℓ = dropLab P e ℓ' →
      dropLab P (Expr.mapSig f hin hout e) (Expr.labelsMap G readers f hin hout e ℓ) =
        dropLab P (Expr.mapSig f hin hout e) (Expr.labelsMap G readers f hin hout e ℓ')
  | _, _, _, .coupon _, ℓ, ℓ', h => by
      have h' : ℓ = ℓ' := h
      rw [h']
  | _, _, _, .id _, ℓ, ℓ', h => by
      have h' : ℓ = ℓ' := h
      rw [h']
  | P, _, _, .read a, ℓ, ℓ', h => by
      change readOrIdLab (S := S') (P 1) a ℓ = readOrIdLab (S := S') (P 1) a ℓ'
      have h' : readOrIdLab (S := S) (P 1) a ℓ = readOrIdLab (S := S) (P 1) a ℓ' := h
      cases hP : P 1 with
      | true =>
          rw [hP] at h'
          exact h'
      | false =>
          rw [hP] at h'
          exact h'
  | P, _, _, .comp e₁ e₂, ℓ, ℓ', h => by
      have h0 : ℓ.1 = ℓ'.1 := congrArg (fun x => x.1) h
      have h1 : dropLab (fun i => P (i + 1)) e₁ ℓ.2.1 = dropLab (fun i => P (i + 1)) e₁ ℓ'.2.1 :=
        congrArg (fun x => x.2.1) h
      have h2 : dropLab (fun i => P (i + (1 + Expr.arity e₁))) e₂ ℓ.2.2 =
          dropLab (fun i => P (i + (1 + Expr.arity e₁))) e₂ ℓ'.2.2 := congrArg (fun x => x.2.2) h
      have i1 := dropLab_labelsMap_congr (fun i => P (i + 1)) e₁ ℓ.2.1 ℓ'.2.1 h1
      have i2 := dropLab_labelsMap_congr (fun i => P (i + (1 + Expr.arity e₁))) e₂ ℓ.2.2 ℓ'.2.2 h2
      change (ℓ.1, dropLab (fun i => P (i + 1)) _ (Expr.labelsMap G readers f hin hout e₁ ℓ.2.1),
          dropLab (fun i => P (i + (1 + Expr.arity (Expr.mapSig f hin hout e₁)))) _
            (Expr.labelsMap G readers f hin hout e₂ ℓ.2.2)) =
        (ℓ'.1, dropLab (fun i => P (i + 1)) _ (Expr.labelsMap G readers f hin hout e₁ ℓ'.2.1),
          dropLab (fun i => P (i + (1 + Expr.arity (Expr.mapSig f hin hout e₁)))) _
            (Expr.labelsMap G readers f hin hout e₂ ℓ'.2.2))
      rw [Expr.arity_mapSig, h0, i1, i2]
  | P, _, _, .tensor e₁ e₂, ℓ, ℓ', h => by
      have h0 : ℓ.1 = ℓ'.1 := congrArg (fun x => x.1) h
      have h1 : dropLab (fun i => P (i + 1)) e₁ ℓ.2.1 = dropLab (fun i => P (i + 1)) e₁ ℓ'.2.1 :=
        congrArg (fun x => x.2.1) h
      have h2 : dropLab (fun i => P (i + (1 + Expr.arity e₁))) e₂ ℓ.2.2 =
          dropLab (fun i => P (i + (1 + Expr.arity e₁))) e₂ ℓ'.2.2 := congrArg (fun x => x.2.2) h
      have i1 := dropLab_labelsMap_congr (fun i => P (i + 1)) e₁ ℓ.2.1 ℓ'.2.1 h1
      have i2 := dropLab_labelsMap_congr (fun i => P (i + (1 + Expr.arity e₁))) e₂ ℓ.2.2 ℓ'.2.2 h2
      change (ℓ.1, dropLab (fun i => P (i + 1)) _ (Expr.labelsMap G readers f hin hout e₁ ℓ.2.1),
          dropLab (fun i => P (i + (1 + Expr.arity (Expr.mapSig f hin hout e₁)))) _
            (Expr.labelsMap G readers f hin hout e₂ ℓ.2.2)) =
        (ℓ'.1, dropLab (fun i => P (i + 1)) _ (Expr.labelsMap G readers f hin hout e₁ ℓ'.2.1),
          dropLab (fun i => P (i + (1 + Expr.arity (Expr.mapSig f hin hout e₁)))) _
            (Expr.labelsMap G readers f hin hout e₂ ℓ'.2.2))
      rw [Expr.arity_mapSig, h0, i1, i2]

end Mirrors

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The untyped datum. -/
local notation "𝐔" => plusRD X R ex
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

/-! ## The prescription of the root -/

/-- **The root prescribes alike at a coordinate** where the codes at a variable of the text at the coordinate agree
and, off the variables, the names of the runs at a reader agree. -/
theorem plusRootPres_eq_of_codes (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) {z z' : 𝒵} {i : ℕ}
    (hvar : ∀ j : Fin ps.length, ps.get j = i → plusCodes ws hE z j = plusCodes ws hE z' j)
    (hnm : (∀ j : Fin ps.length, ps.get j ≠ i) → (∃ x, (𝐓𝐋𝐔).kindAt 1 E i = .reader x) → hid z i = hid z' i) :
    plusRootPres ws hE hid z i = plusRootPres ws hE hid z' i := by
  by_cases hsel : ∃ j : Fin ps.length, ps.get j = i
  · obtain ⟨j, hj⟩ := hsel
    subst hj
    rw [plusRootPres_sel, plusRootPres_sel, hvar j rfl]
  · exact plusRootPres_eq_of_names hid (fun j hj => hsel ⟨j, hj⟩) (hnm fun j hj => hsel ⟨j, hj⟩)

set_option maxHeartbeats 4000000 in
/-- **The labels of the local tensor of a disc of Rule 1 with the colour readers replaced agree** at two tuples with
the same codes at the variables among the coordinates of the local tensor and the same names of the runs at its hidden
readers that are not replaced (Lemmas 14.47, 14.55): for a disc `comp eΛ eb` standing in the closed expression. -/
theorem plusDropLab_left_eq (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    {u w v : List (Fin (𝐔).letters)} {eΛ : Expr (𝐔).signature u w} {eb : Expr (𝐔).signature w v}
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ eb)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ eb) lab 1 E (plusRootLab ws hE hid) p W o r') (P : ℕ → Bool) {z z' : 𝒵}
    (hvar : ∀ j : Fin ps.length, o + 1 ≤ ps.get j → ps.get j < o + 1 + Expr.arity eΛ →
      plusCodes ws hE z j = plusCodes ws hE z' j)
    (hnm : ∀ i < Expr.arity eΛ, ¬ DropSlot (fun i => P (i + 1)) eΛ i → (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → hid z (i + 1 + o) = hid z' (i + 1 + o)) :
    dropLab (fun i => P (i + 1)) eΛ (lab z).2.1 = dropLab (fun i => P (i + 1)) eΛ (lab z').2.1 := by
  have hl := hD.fillL (plusRootPres ws hE hid) rfl
  subst hl
  change dropLab (fun i => P (i + 1)) eΛ
      (SymPlGH.Evaluation.Odd.Record.fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex)) (plusRD_readerCount_pos X R ex)
        (plusAct X R ex) (fun i => plusRootPres ws hE hid z (i + 1 + o)) r' eΛ) =
    dropLab (fun i => P (i + 1)) eΛ
      (SymPlGH.Evaluation.Odd.Record.fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex)) (plusRD_readerCount_pos X R ex)
        (plusAct X R ex) (fun i => plusRootPres ws hE hid z' (i + 1 + o)) r' eΛ)
  refine dropLab_fillL_congr (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex)) (plusRD_readerCount_pos X R ex)
    (plusAct X R ex) _ _ _ r' eΛ fun i hi hd => ?_
  exact plusRootPres_eq_of_codes hid (fun j hj => hvar j (by omega) (by omega)) (hnm i hi hd)

/-- **The numbers of a front at front variables agree** at two tuples on which the root prescribes alike at the front
variables. -/
theorem plusFrontNums_eq (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (ls : List (Fin (𝐔).letters))
    (fv : List ℕ) {z z' : 𝒵}
    (hpres : ∀ m < ls.length, plusRootPres ws hE hid z (fv.getD m 0) = plusRootPres ws hE hid z' (fv.getD m 0)) :
    frontOfNums ls (fun m a => plusPresNum ws hE hid z (fv.getD m 0) a) =
      frontOfNums ls (fun m a => plusPresNum ws hE hid z' (fv.getD m 0) a) :=
  frontOfNums_congr_pos ls _ _ fun m hm => funext fun a => by
    unfold plusPresNum
    rw [hpres m hm]

/-! ## The decoding of the local data of a key of Rule 1 -/

section CastComp

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The labels of the local tensor of a composite carried along an equality of composites. -/
theorem cast_comp_labels_fst {u w v : List (Fin n)} {f f' : Expr S u w} {g g' : Expr S w v}
    (h : Expr.comp f g = Expr.comp f' g') (x y : Expr.Labels G readers (Expr.comp f g)) (hxy : x.2.1 = y.2.1) :
    (cast (congrArg (Expr.Labels G readers) h) x).2.1 = (cast (congrArg (Expr.Labels G readers) h) y).2.1 := by
  cases h
  exact hxy

end CastComp

variable {u w v : List (Fin (𝐔).letters)} {eΛ₀ : Expr (𝐔).signature u w} {eb₀ : Expr (𝐔).signature w v}
  {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
  (lw : List W' → List (Fin (𝐔).letters)) (b : Body W' A') (Q : ℕ → Bool)

/-- The local tensor of a key of Rule 1 in the signature with mirrors, with the colour readers replaced. -/
abbrev c1PlusLam (eΛ₀ : Expr (𝐔).signature u w) : Expr (𝐔).withMirrors.signature u w :=
  dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ₀)

/-- The body of a key of Rule 1 in the signature with mirrors, with the colour readers replaced. -/
abbrev c1PlusBody (eΛ₀ : Expr (𝐔).signature u w) (eb₀ : Expr (𝐔).signature w v) :
    Expr (𝐔).withMirrors.signature w v :=
  dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ₀)))) ((𝐔).toMirrors eb₀)

/-- **The labels of a key of Rule 1** at labels of its disc: with the colour readers replaced, read with mirrors
(`dropMirrorLab`). -/
abbrev c1PlusMu (lab : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)) :
    Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀)) :=
  dropMirrorLab (𝐔) Q (Expr.comp eΛ₀ eb₀) (dropLab Q (Expr.comp eΛ₀ eb₀) lab)

/-- A decorated labelling carried along an equality of expressions is decorated. -/
theorem plusDecorated_cast {S : CouponSignature (𝐔).letters} (r : Equiv.Perm (ClassVariant D DL DR C))
    {u v : List (Fin (𝐔).letters)} {e e' : Expr S u v} (h : e = e')
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e) (hd : PlusDecorated ws hE words dflt r e lab) :
    PlusDecorated ws hE words dflt r e'
      (fun z => cast (congrArg (Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)) h) (lab z)) := by
  subst h
  exact hd

theorem c1KeyLab_congr_tw {a : ArrCode (𝐔).letters}
    (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a)
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀)))
    {tw tw' : TSel (𝐫𝐝)} (e : tw = tw') (h : tw.letters = v) (h' : tw'.letters = v) :
    c1KeyLab hw lw b _ _ harr μ tw h = c1KeyLab hw lw b _ _ harr μ tw' h' := by
  subst e
  rfl

set_option maxHeartbeats 4000000 in
/-- **The local data of a key of Rule 1 agree at two tuples of `Inv` with the same codes and names at their
coordinates** (Lemmas 14.47, 14.50, 14.55): let the disc `comp eΛ₀ eb₀` of the key stand in the closed expression,
with the readers at the colour turns `Q` replaced and the arrangement of its body with the code `a`. At two tuples of
`Inv` with the same codes at the variables among the coordinates of the local tensor, the same names of the runs at
the listed turns `js` (at the turn coordinates `wc`), which cover the hidden readers of the local tensor that are not
replaced, and the same prescription at the front variables `fv`, the labels of the local tensor, the legs with their
holes erased and the last leg of the key agree. -/
theorem c1PlusDatum_eq (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed ws hE words dflt hid)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a) (fv : List ℕ)
    (wc js : List ℕ)
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → ∃ m ∈ js, wc.getD m 0 = i + 1 + o)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) {z z' : 𝒵}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) (hz' : plusInv (le_refl _) (plusX X R ex) ws hE words z')
    (h1 : ∀ j : Fin ps.length, o + 1 ≤ ps.get j → ps.get j < o + 1 + Expr.arity eΛ₀ →
      plusCodes ws hE z j = plusCodes ws hE z' j)
    (h2 : ∀ m ∈ js, hid z (wc.getD m 0) = hid z' (wc.getD m 0))
    (h3 : ∀ m ∈ c1LegPos (n := (𝐔).letters) (S := (𝐔).withMirrors.signature) b (c1PlusBody Q eΛ₀ eb₀),
      plusRootPres ws hE hid z (fv.getD m 0) = plusRootPres ws hE hid z' (fv.getD m 0)) :
    c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (lab z)) = c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (lab z')) ∧
      eraseHoles (c1RItems (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) ρ a.1 a.2 (c1KeyLab hw lw b _ _ harr (c1PlusMu Q (lab z))
        (frontOfNums v fun m a => plusPresNum ws hE hid z (fv.getD m 0) a) (frontOfNums_letters _ _))) =
        eraseHoles (c1RItems (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) ρ a.1 a.2 (c1KeyLab hw lw b _ _ harr
          (c1PlusMu Q (lab z')) (frontOfNums v fun m a => plusPresNum ws hE hid z' (fv.getD m 0) a)
          (frontOfNums_letters _ _))) ∧
      c1RTailOf a.1 a.2 (c1KeyLab hw lw b _ _ harr (c1PlusMu Q (lab z))
        (frontOfNums v fun m a => plusPresNum ws hE hid z (fv.getD m 0) a) (frontOfNums_letters _ _)) =
        c1RTailOf a.1 a.2 (c1KeyLab hw lw b _ _ harr (c1PlusMu Q (lab z'))
          (frontOfNums v fun m a => plusPresNum ws hE hid z' (fv.getD m 0) a) (frontOfNums_letters _ _)) := by
  have hdec : PlusDecorated ws hE words dflt r' (Expr.comp (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀))
      (fun z => c1PlusMu Q (lab z)) :=
    plusDecorated_cast r' (toMirrors_dropReads (𝐔) Q (Expr.comp eΛ₀ eb₀)) _
      (plusDecorated_toMirrors r' _ _ (plusDecorated_dropReads Q r' _ _
        (plusDecorated_discAt hD (plusRootLab_decorated hid hh))))
  have hΛ : dropLab (fun i => Q (i + 1)) eΛ₀ (lab z).2.1 = dropLab (fun i => Q (i + 1)) eΛ₀ (lab z').2.1 :=
    plusDropLab_left_eq hid hD Q h1 fun i hi hd hnv hrd => by
      obtain ⟨m, hm, he⟩ := hcov i hi hd hnv hrd
      rw [← he]
      exact h2 m hm
  have hΛm : (c1PlusMu Q (lab z)).2.1 = (c1PlusMu Q (lab z')).2.1 := by
    refine cast_comp_labels_fst (toMirrors_dropReads (𝐔) Q (Expr.comp eΛ₀ eb₀)) _ _ ?_
    change (𝐔).labelsToMirrors _ (dropLab (fun i => Q (i + 1)) eΛ₀ (lab z).2.1) =
      (𝐔).labelsToMirrors _ (dropLab (fun i => Q (i + 1)) eΛ₀ (lab z').2.1)
    exact congrArg _ hΛ
  have ht : legTwAgree (n := (𝐔).letters) (S := (𝐔).withMirrors.signature) (readers := 𝐫𝐝) b
      (c1PlusBody Q eΛ₀ eb₀) (frontOfNums v fun m a => plusPresNum ws hE hid z (fv.getD m 0) a)
      (frontOfNums v fun m a => plusPresNum ws hE hid z' (fv.getD m 0) a) :=
    legTwAgree_of_legPos (n := (𝐔).letters) (S := (𝐔).withMirrors.signature) (readers := 𝐫𝐝) b
      (c1PlusBody Q eΛ₀ eb₀) _ _
      fun m hm => funext fun a => by
      unfold plusPresNum
      rw [h3 m hm]
  have hlegs := legLabsEq_of_plusDecorated hw lw r' b _ harr (fun z => (c1PlusMu Q (lab z)).2.2) hdec.2.1 z z'
    hz hz'
  obtain ⟨e1, e2⟩ := c1KeyDatum_eq_nums (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) hw lw b _ _ harr ρ (c1PlusMu Q (lab z))
    (c1PlusMu Q (lab z')) _ _ (frontOfNums_letters _ _) (frontOfNums_letters _ _) hlegs ht
  exact ⟨congrArg (castOutLab (c1Key_src hw lw b _ harr) _) hΛm, e1, e2⟩

set_option maxHeartbeats 4000000 in
/-- **The local data of a key of Rule 1 are functions of a label separating the codes and the names at their
coordinates** (the fact `C1DecodeHyp`; Lemmas 14.47, 14.50, 14.55): under the hypotheses of `c1PlusDatum_eq` at any
two tuples of `Inv` with the same label `loc`, the labels of the local tensor, the legs and the last leg of the key
are functions of `loc` on `Inv`. -/
theorem c1DecodeHyp_plus (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed ws hE words dflt hid)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a) (fv : List ℕ)
    (wc js : List ℕ)
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → ∃ m ∈ js, wc.getD m 0 = i + 1 + o)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) {Λs : Type} (z₀ : 𝒵) (loc : 𝒵 → Λs)
    (hloc : ∀ z z', plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusInv (le_refl _) (plusX X R ex) ws hE words z' → loc z = loc z' →
      (∀ j : Fin ps.length, o + 1 ≤ ps.get j → ps.get j < o + 1 + Expr.arity eΛ₀ →
        plusCodes ws hE z j = plusCodes ws hE z' j) ∧
      (∀ m ∈ js, hid z (wc.getD m 0) = hid z' (wc.getD m 0)) ∧
      (∀ m ∈ c1LegPos (n := (𝐔).letters) (S := (𝐔).withMirrors.signature) b (c1PlusBody Q eΛ₀ eb₀),
        plusRootPres ws hE hid z (fv.getD m 0) = plusRootPres ws hE hid z' (fv.getD m 0))) :
    ∃ (μΛF : Λs → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (c1KeyLam hw lw b _ _ harr))
      (itemsL : Λs → List (C1RItem (𝐔).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝)
        (Equiv.Perm (ClassVariant D DL DR C)) (plusML X R ex).blocks))
      (tailL : Λs → C1RTail (𝐔).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝)),
      C1DecodeHyp (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) (plusInv (le_refl _) (plusX X R ex) ws hE words) ρ a.1 a.2
        (c1KeyLam hw lw b _ _ harr) (fun z => c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (lab z)))
        (fun z => c1KeyLab hw lw b _ _ harr (c1PlusMu Q (lab z))
          (frontOfNums v fun m a => plusPresNum ws hE hid z (fv.getD m 0) a) (frontOfNums_letters _ _))
        loc μΛF itemsL tailL :=
  c1DecodeHyp_of_fibres (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) _ a.1 a.2 _ _ _ ρ z₀ loc fun z z' hz hz' hl =>
    let h := hloc z z' hz hz' hl
    c1PlusDatum_eq hw lw b Q hid hh hD harr fv wc js hcov ρ hz hz' h.1 h.2.1 h.2.2

/-- The labels of the text named by a tuple of `Inv`. -/
def PlusLabDom (ℓ : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) : Prop :=
  ∃ z : 𝒵, plusInv (le_refl _) (plusX X R ex) ws hE words z ∧ plusLab ws hE z = some ℓ

set_option maxHeartbeats 4000000 in
/-- **The local data of a key of Rule 1 at the labels of the text are functions of a label separating the codes and
the names at their coordinates** (the fact `C1DecodeHyp` on the labels of the text named by the tuples of `Inv`): as
`c1DecodeHyp_plus`, with the labels `μL ℓ` and the numbers `twL ℓ` of the key at the labels `ℓ` of the text those at
any tuple naming `ℓ`, and the hypotheses at any two tuples naming labels with the same label `loc`. -/
theorem c1DecodeHyp_plusLab (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed ws hE words dflt hid)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a) (fv : List ℕ)
    (wc js : List ℕ)
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → ∃ m ∈ js, wc.getD m 0 = i + 1 + o)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μL : (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) →
      Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀)))
    (twL : (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) → TSel (𝐫𝐝))
    (htwL : ∀ ℓ, (twL ℓ).letters = v)
    (hμL : ∀ z ℓ, plusLab ws hE z = some ℓ → μL ℓ = c1PlusMu Q (lab z))
    (htw : ∀ z ℓ, plusLab ws hE z = some ℓ → twL ℓ = frontOfNums v fun m a => plusPresNum ws hE hid z (fv.getD m 0) a)
    {Λs : Type} (ℓ₀ : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex)))
    (loc : (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) → Λs)
    (hloc : ∀ z z' ℓ ℓ', plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusInv (le_refl _) (plusX X R ex) ws hE words z' → plusLab ws hE z = some ℓ → plusLab ws hE z' = some ℓ' →
      loc ℓ = loc ℓ' →
      (∀ j : Fin ps.length, o + 1 ≤ ps.get j → ps.get j < o + 1 + Expr.arity eΛ₀ →
        plusCodes ws hE z j = plusCodes ws hE z' j) ∧
      (∀ m ∈ js, hid z (wc.getD m 0) = hid z' (wc.getD m 0)) ∧
      (∀ m ∈ c1LegPos (n := (𝐔).letters) (S := (𝐔).withMirrors.signature) b (c1PlusBody Q eΛ₀ eb₀),
        plusRootPres ws hE hid z (fv.getD m 0) = plusRootPres ws hE hid z' (fv.getD m 0))) :
    ∃ (μΛF : Λs → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (c1KeyLam hw lw b _ _ harr))
      (itemsL : Λs → List (C1RItem (𝐔).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝)
        (Equiv.Perm (ClassVariant D DL DR C)) (plusML X R ex).blocks))
      (tailL : Λs → C1RTail (𝐔).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝)),
      C1DecodeHyp (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) (PlusLabDom (words := words) (hE := hE)) ρ a.1 a.2
        (c1KeyLam hw lw b _ _ harr) (fun ℓ => c1KeyMuLam hw lw b _ _ harr (μL ℓ))
        (fun ℓ => c1KeyLab hw lw b _ _ harr (μL ℓ) (twL ℓ) (htwL ℓ)) loc μΛF itemsL tailL := by
  refine c1DecodeHyp_of_fibres (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) _ a.1 a.2 _ _ _ ρ ℓ₀ loc
    fun ℓ ℓ' hℓ hℓ' hl => ?_
  obtain ⟨z, hz, hzℓ⟩ := hℓ
  obtain ⟨z', hz', hzℓ'⟩ := hℓ'
  obtain ⟨h1, h2, h3⟩ := hloc z z' ℓ ℓ' hz hz' hzℓ hzℓ' hl
  obtain ⟨e0, e1, e2⟩ := c1PlusDatum_eq hw lw b Q hid hh hD harr fv wc js hcov ρ hz hz' h1 h2 h3
  rw [hμL z ℓ hzℓ, hμL z' ℓ' hzℓ', c1KeyLab_congr_tw hw lw b Q harr _ (htw z ℓ hzℓ) (htwL ℓ),
    c1KeyLab_congr_tw hw lw b Q harr _ (htw z' ℓ' hzℓ') (htwL ℓ')]
  · exact ⟨e0, e1, e2⟩
  all_goals exact frontOfNums_letters _ _

set_option maxHeartbeats 4000000 in
/-- **The condition of the map of Rule 1 at a key, at the labels of the text, is read off the local label** (the fact
`C1CondIffHyp`; Lemma 14.50: `Λ_𝐥` is zero where the lists do not compose): at the right lift `ρ` of the disc, with the
local data decoded (`C1DecodeHyp`, from `c1DecodeHyp_plusLab`), the condition of `rule1Lam` at the labels `μL ℓ` of the
key is `c1CondOf` at the local label, whatever the values and codes of the discs of the body. The tensor products and
the list of the disc compose by the decoration on `Inv` (`c1TensorsAgree_c1KeyLab`, `c1KeyTop_eq`). -/
theorem c1CondIffHyp_plusLab (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed ws hE words dflt hid)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a)
    (mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim ((𝐔).withMirrors.signature.output k))
      (WordIdx (𝐓𝐋𝐔).dim ((𝐔).withMirrors.signature.input k)) (routeLetters X).K.K)
    (A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg
      (routeLetters X).K.K)
    (c : Fin (plusML X R ex).blocks)
    (μL : (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) →
      Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀)))
    (twL : (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) → TSel (𝐫𝐝))
    (htwL : ∀ ℓ, (twL ℓ).letters = v)
    (hμL : ∀ z ℓ, plusLab ws hE z = some ℓ → μL ℓ = c1PlusMu Q (lab z))
    {Λs : Type} (loc : (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) → Λs)
    (μΛF : Λs → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (c1KeyLam hw lw b _ _ harr))
    (itemsL : Λs → List (C1RItem (𝐔).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝)
      (Equiv.Perm (ClassVariant D DL DR C)) (plusML X R ex).blocks))
    (tailL : Λs → C1RTail (𝐔).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝))
    (hdecL : C1DecodeHyp (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) (PlusLabDom (words := words) (hE := hE)) r' a.1 a.2
      (c1KeyLam hw lw b _ _ harr) (fun ℓ => c1KeyMuLam hw lw b _ _ harr (μL ℓ))
      (fun ℓ => c1KeyLab hw lw b _ _ harr (μL ℓ) (twL ℓ) (htwL ℓ)) loc μΛF itemsL tailL)
    {r : ℕ} (innerV : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (plusML X R ex).blocks →
      (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) → (plusML X R ex).PRow)
    (code : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (plusML X R ex).blocks →
      (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) → Fin r) :
    C1CondIffHyp (laws := plusTD_laws X R ex) (𝐓𝐋𝐔) mat A (𝐡𝐫) (plusAct X R ex)
      (PlusLabDom (words := words) (hE := hE)) r' c a.1 a.2 (c1KeyLam hw lw b _ _ harr)
      (fun ℓ => c1KeyMuLam hw lw b _ _ harr (μL ℓ)) (fun ℓ => c1KeyTop _ _ (μL ℓ))
      (fun ℓ => c1KeyLab hw lw b _ _ harr (μL ℓ) (twL ℓ) (htwL ℓ)) loc
      (fun x _ => c1CondOf (plusTD_laws X R ex) (𝐓𝐋𝐔) mat A (plusAct X R ex) r' a.1 a.2 (c1KeyLam hw lw b _ _ harr)
        μΛF itemsL tailL x) innerV code := by
  have hdec : PlusDecorated ws hE words dflt r' (Expr.comp (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀))
      (fun z => c1PlusMu Q (lab z)) :=
    plusDecorated_cast r' (toMirrors_dropReads (𝐔) Q (Expr.comp eΛ₀ eb₀)) _
      (plusDecorated_toMirrors r' _ _ (plusDecorated_dropReads Q r' _ _
        (plusDecorated_discAt hD (plusRootLab_decorated hid hh))))
  refine c1CondIffHyp_of_decode (𝐓𝐋𝐔) mat A (𝐡𝐫) (plusAct X R ex) _ r' c a.1 a.2 _ _ _ _ loc μΛF itemsL tailL hdecL
    (fun ℓ hℓ => ?_) (fun ℓ hℓ => ?_) innerV code
  · obtain ⟨z, hz, hzℓ⟩ := hℓ
    refine c1TensorsAgree_c1KeyLab (𝐓𝐋𝐔) (plusAct X R ex) hw lw b _ _ harr r' (μL ℓ) (twL ℓ) (htwL ℓ) ?_
    rw [hμL z ℓ hzℓ]
    exact tensorSpine_of_plusDecorated r' _ (fun z => (c1PlusMu Q (lab z)).2.2) hdec.2.1 z hz
  · obtain ⟨z, hz, hzℓ⟩ := hℓ
    refine c1KeyTop_eq (𝐓𝐋𝐔) (plusAct X R ex) hw lw b _ _ harr r' (μL ℓ) (twL ℓ) (htwL ℓ) ?_
    rw [hμL z ℓ hzℓ]
    exact hdec.2.2 z hz

end SymPlGH.Paper.Section14Record
