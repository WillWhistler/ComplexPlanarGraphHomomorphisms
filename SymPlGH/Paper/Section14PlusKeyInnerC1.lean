module

public import SymPlGH.Paper.Section14PlusKeyInnerVals
public import SymPlGH.Paper.Section14PlusDiscC1KeyData
public import SymPlGH.Paper.Section14PlusDiscHvalDrop
public import SymPlGH.Paper.Section14PlusDiscC1Arr

/-!
# The values and top labels of the keys of the discs of a key of Rule 1, at the code of its body (proof of Lemma 14.36)

At a key of Rule 1 whose expansion `comp eΛ eb₀` stands at the position `p` of the closed expression, read with
mirrors and with the readers at the colour turns replaced, the keys of the discs of its body with the colour summands
summed (`plusC1InnerKey`: the disc `j` of the body at its position in the juxtaposition, at the lift of the disc `j` of
the decoded arrangement, at any station) have as their values the station rows of the discs of the filling of the
decoded arrangement (`C1InnerValsHyp`) and as their top labels the lists of the holes of its reduced items
(`C1InnerTopsHyp`): `plusC1_inner_hyps`.

* `pathWO_mapSig`, `bodyDiscPaths_length`, `plus_bodyFits`: the exterior words and coordinates in another signature,
  the number of the discs of an arrangement, and the fronts of the factors of the expansion of a body;
* `c1FrontLifts_cast`, `c1Front_sigma`: the lifts, rows and lists of arrangements read at equal arrangements;
* `plusC1InnerKey`, `plusC1InnerV`, `plusC1InnerTop`, `plusC1_inner_hyps`: **the keys of the discs of the body, their
  values and top labels, and the facts `C1InnerValsHyp`, `C1InnerTopsHyp`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

/-! ## Positions in another signature; arrangements read at equal arrangements -/

section Generic

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

theorem pathWO_cast_coupon (k' : Fin S'.coupons) {u v : List (Fin n)} (ha : S'.input k' = u) (hb : S'.output k' = v)
    (s : Step) (p : List Step) : pathWO (hb ▸ ha ▸ (Expr.coupon k' : Expr S' _ _) : Expr S' u v) (s :: p) = ([], 0)
        := by
  subst ha hb
  cases s <;> rfl

theorem pathWO_nil {S₀ : CouponSignature n} {u v : List (Fin n)} (e : Expr S₀ u v) : pathWO e [] = ([], 0) := by
  cases e <;> rfl

/-- **The exterior word and the coordinate of a position do not change in another signature.** -/
theorem pathWO_mapSig : ∀ {u v : List (Fin n)} (e : Expr S u v) (p : List Step),
    pathWO (Expr.mapSig f hin hout e) p = pathWO e p
  | _, _, e, [] => by rw [pathWO_nil, pathWO_nil]
  | _, _, .coupon k, s :: p => by
      rw [show pathWO (Expr.coupon k : Expr S _ _) (s :: p) = ([], 0) by cases s <;> rfl]
      exact pathWO_cast_coupon (f k) (hin k) (hout k) s p
  | _, _, .id w, s :: p => by cases s <;> rfl
  | _, _, .read a, s :: p => by cases s <;> rfl
  | _, _, .comp g h, s :: p => by
      cases s
      · change ((pathWO (Expr.mapSig f hin hout g) p).1, (pathWO (Expr.mapSig f hin hout g) p).2 + 1) = _
        rw [pathWO_mapSig g p]
        rfl
      · change ((pathWO (Expr.mapSig f hin hout h) p).1,
          (pathWO (Expr.mapSig f hin hout h) p).2 + (1 + Expr.arity (Expr.mapSig f hin hout g))) = _
        rw [pathWO_mapSig h p, Expr.arity_mapSig]
        rfl
      · rfl
      · rfl
  | _, _, .tensor g h, s :: p => by
      cases s
      · rfl
      · rfl
      · change ((pathWO (Expr.mapSig f hin hout g) p).1 ++ _, (pathWO (Expr.mapSig f hin hout g) p).2 + 1) = _
        rw [pathWO_mapSig g p]
        rfl
      · change ((pathWO (Expr.mapSig f hin hout h) p).1,
          (pathWO (Expr.mapSig f hin hout h) p).2 + (1 + Expr.arity (Expr.mapSig f hin hout g))) = _
        rw [pathWO_mapSig h p, Expr.arity_mapSig]
        rfl

variable {Wd Ad : Type} (wl : List Wd → ℕ)

/-- **The arrangement of a body on an expression whose factors fit has as many discs as the body.** -/
theorem bodyDiscPaths_length : ∀ (b : Body Wd Ad) {u v : List (Fin n)} (e : Expr S u v), BodyFits wl b e →
    (c1FrontOf b e).holes = (bodyDiscPaths b).length
  | .nil, _, _, _, _ => rfl
  | .disc d r, _, _, .tensor _ e₂, h => by
      change 1 + (c1FrontOf r e₂).holes = ((d, [Step.tens_l]) :: (bodyDiscPaths r).map _).length
      rw [List.length_cons, List.length_map, bodyDiscPaths_length r e₂ h.2, Nat.add_comm]
  | .leg w r, _, _, .tensor _ e₂, h => by
      change 0 + (c1FrontOf r e₂).holes = ((bodyDiscPaths r).map _).length
      rw [List.length_map, bodyDiscPaths_length r e₂ h.2, Nat.zero_add]
  | .disc _ _, _, _, .coupon _, h => h.elim
  | .disc _ _, _, _, .id _, h => h.elim
  | .disc _ _, _, _, .read _, h => h.elim
  | .disc _ _, _, _, .comp _ _, h => h.elim
  | .leg _ _, _, _, .coupon _, h => h.elim
  | .leg _ _, _, _, .id _, h => h.elim
  | .leg _ _, _, _, .read _, h => h.elim
  | .leg _ _, _, _, .comp _ _, h => h.elim

variable {H : Type} [Group H] (σ : Fin n → H)

/-- **The lifts of an arrangement read at an equal arrangement.** -/
theorem c1FrontLifts_cast (ρ : H) {D E : Σ u v : List (Fin n), C1Front S u v} (h : E = D) (j : Fin D.2.2.holes) :
    c1FrontLifts σ ρ D.2.2 j = c1FrontLifts σ ρ E.2.2 (Fin.cast (congrArg (fun p => p.2.2.holes) h).symm j) := by
  subst h
  rfl

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (T : LiftedLetters R n H)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The lifts, rows and lists of the arrangements of a body on equal labelled expressions agree.** -/
theorem c1Front_sigma (b : Body Wd Ad) (ρ : H) {w v : List (Fin n)} {E E' : Expr S w v} (hE : E = E')
    {μ : Expr.Labels R.Perms readers E} {μ' : Expr.Labels R.Perms readers E'}
    (h : (⟨E, μ⟩ : Σ x : Expr S w v, Expr.Labels R.Perms readers x) = ⟨E', μ'⟩) (tw : TSel readers)
    (htw : tw.letters = v) (j : Fin (c1FrontOf b E).holes) :
    c1FrontLifts T.σ ρ (c1FrontOf b E) j =
        c1FrontLifts T.σ ρ (c1FrontOf b E') (Fin.cast (congrArg (fun x => (c1FrontOf b x).holes) hE) j) ∧
      (∀ c, c1FrontRows ML T mat A hreaders ρ (c1FrontOf b E) (c1LocalOf b E μ tw htw) (c1FillingOf b E μ) j c =
        c1FrontRows ML T mat A hreaders ρ (c1FrontOf b E') (c1LocalOf b E' μ' tw htw) (c1FillingOf b E' μ')
          (Fin.cast (congrArg (fun x => (c1FrontOf b x).holes) hE) j) c) ∧
      c1FrontTops (c1FrontOf b E) (c1LocalOf b E μ tw htw) j =
        c1FrontTops (c1FrontOf b E') (c1LocalOf b E' μ' tw htw)
          (Fin.cast (congrArg (fun x => (c1FrontOf b x).holes) hE) j) := by
  cases h
  exact ⟨rfl, fun _ => rfl, rfl⟩

end Generic

/-! ## The fronts of the factors of the expansion of a body -/

section Fits

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {dimE : ℕ → ℕ}

/-- **The factors of the expansion of a body have the fronts of its items** (the legs on listed letters). -/
theorem plus_bodyFits (h : PieceHyps Cat ws dimE) :
    ∀ (b : Body Letter (Section14Composite.Piece P)) {u v : List (Fin P.R.letters)} {eb : Expr P.R.signature u v} {pb
        : List ℕ},
      CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (b.term (plusKinds Cat ws))) =
        some (⟨u, v, eb⟩, pb) → Body.LegsListed Cat b → PartsDen Cat ws (b.term (plusKinds Cat ws)) →
      b.Valid (plusKinds Cat ws) → BodyFits List.length b eb
  | .nil, _, _, _, _, _, _, _, _ => trivial
  | .disc d r, u, v, eb, pb, he, hl, hd, hv => by
      change CExpr.expandVars P.X (Cat.plusProgram ws)
        (.tensor (flatten Cat ws (d.term (plusKinds Cat ws))) (flatten Cat ws (r.term (plusKinds Cat ws)))) = _ at he
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, hE, -⟩ := expandVars_tensor_inv he
      cases hE
      have hd' := partsDen_tensor_iff.mp hd
      obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h hd'.1 hv.1
      have hx := Option.some.inj (h₁.symm.trans h₀)
      have hv₁ : v₁ = (d.front (plusKinds Cat ws)).map P.X.letterOf := congrArg (fun x => x.1.2.1) hx
      refine ⟨?_, plus_bodyFits h r h₂ hl hd'.2 hv.2⟩
      rw [hv₁, List.length_map, dFrontLen_length]
  | .leg w r, u, v, eb, pb, he, hl, hd, hv => by
      change CExpr.expandVars P.X (Cat.plusProgram ws)
        (.tensor (flatten Cat ws (.ident w)) (flatten Cat ws (r.term (plusKinds Cat ws)))) = _ at he
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, hE, -⟩ := expandVars_tensor_inv he
      cases hE
      have hd' := partsDen_tensor_iff.mp hd
      have h₀ := expandVars_flatten_ident Cat ws w hl.1
      have hx := Option.some.inj (h₁.symm.trans h₀)
      have hv₁ : v₁ = w.map P.X.letterOf := congrArg (fun x => x.1.2.1) hx
      refine ⟨?_, plus_bodyFits h r h₂ hl.2 hd'.2 hv⟩
      rw [hv₁, List.length_map]

end Fits

/-! ## The facts of the keys of the discs of a key of Rule 1 -/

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
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The discs of the keys. -/
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
  (cq : (r₀ : Record) → PlusClosedText X Cp r₀ → ℕ → Bool)

/-- The discs of a body with their positions, a disc being read off its index. -/
abbrev plusHolePath (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (j : ℕ) : 𝐃 × List Step :=
  (bodyDiscPaths b).getD j (Disc.bend [], [])

/-- **The key of the disc `j` of the body of a key of Rule 1** at the position `p`, at the station `c`: the disc `j`
of the body at its position in the juxtaposition, at the lift of the disc `j` of the arrangement of the code `a` at the
right lift `ρ`. -/
def plusC1InnerKey (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ρ : Equiv.Perm 𝐕) {a : ArrCode (𝐔).withMirrors.letters}
    (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes) (c : Fin (𝐌).blocks) : PlusDiscKey X :=
  ((plusHolePath X b j.1).1, p ++ Step.compR :: (plusHolePath X b j.1).2,
    (c1FrontLifts (𝐓𝐋𝐔).σ ρ (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2 j, c))

/-- **The values of the keys of the discs of the body** at the labels a tuple names, `0` where it names none. -/
def plusC1InnerV (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ρ : Equiv.Perm 𝐕) {a : ArrCode (𝐔).withMirrors.letters}
    (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes) (c : Fin (𝐌).blocks) (z : PlusTextTuple X r₀ t) :
    (𝐌).PRow :=
  (plusLab (runWs X Cp r₀) t.hE z).elim 0 fun ℓ =>
    (plusKeyDiscSum X hid frZ dfl cq r₀ t (plusC1InnerKey X b p ρ j c) (words := words)).val ℓ

/-- **The top labels of the keys of the discs of the body** (at the station `c₀`) at the labels a tuple names, `1`
where it names none. -/
def plusC1InnerTop (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ρ : Equiv.Perm 𝐕) (c₀ : Fin (𝐌).blocks) {a : ArrCode (𝐔).withMirrors.letters}
    (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes) (z : PlusTextTuple X r₀ t) : 𝐏 :=
  (plusLab (runWs X Cp r₀) t.hE z).elim 1 fun ℓ =>
    plusKeyTopZ X (plusKeyDiscSum X hid frZ dfl cq (words := words)) (some ⟨r₀, t⟩) (plusC1InnerKey X b p ρ j c₀) ℓ

set_option maxHeartbeats 8000000 in
/-- **The facts `C1InnerValsHyp` and `C1InnerTopsHyp` of a key of Rule 1** (Lemma 14.50, in the proof of Lemma 14.36):
let the expansion `comp eΛ eb₀` of a disc of Rule 1 with body `b` stand at the position `p` of the closed expression
(at the coordinate `oP`), the factors of `eb₀` having the fronts of the items of the body, and let the front numbers of
the keys be read at the coordinates `fvp` of their positions, those of the discs of the body given by the construction.
Read with mirrors, with the readers at the colour turns `Q` replaced, let the arrangement of `b` have the code `a`, the
labels `μ z` of the composite having, on the body, the labels of the disc read down, and the front numbers `tw z` being
read at the coordinates of `p`. Then at the tuples that name labels, the keys of the discs of the body with the colour
summands summed have as values the station rows of the discs of the filling of the decoded arrangement and as top labels
the lists of the holes of its reduced items. -/
theorem plusC1_inner_hyps (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) {u w v : List (Fin (𝐔).letters)} (eΛ : Expr (𝐔).signature u w) (eb₀ : Expr (𝐔).signature w v)
    (labP : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) (Evaluation.Odd.Record.Expr.comp eΛ eb₀)) {WP : List (Fin
        (𝐔).letters)} {oP : ℕ}
    {rP : Equiv.Perm 𝐕}
    (hd : DiscAt (𝐓𝐋𝐔).σ (Evaluation.Odd.Record.Expr.comp eΛ eb₀) labP 1 t.E (plusRootLab (runWs X Cp r₀) t.hE (hid
        r₀ t)) p WP oP rP)
    (Q : ℕ → Bool) (hQ : ∀ i, Q i = cq r₀ t (i + oP)) (hfit : BodyFits List.length b eb₀)
    (leaf : 𝐃 → Bool) (capV : List Step → 𝐃 → List ℕ) (N : PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
    (fvp : List Step → List ℕ) (hfr : ∀ (k : PlusDiscKey X) z, frZ r₀ t k z = numsAt (N z) (fvp k.2.1))
    (hlook : ∀ y ∈ bodyFrontVarsOf List.length leaf capV (p ++ [Step.compR]) (fvp p) b, fvp y.1 = y.2)
    (ρ : Equiv.Perm 𝐕) (hw : 𝐃 → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
    (lw : List Letter → List (Fin (𝐔).letters)) {a : ArrCode (𝐔).withMirrors.letters}
    (harr : arrOf hw lw b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) =
      some a)
    (μ : PlusTextTuple X r₀ t → (𝐔).withMirrors.Perms ×
      Expr.Labels (𝐔).withMirrors.Perms (𝐔).withMirrors.readerCount
        (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ)) ×
      Expr.Labels (𝐔).withMirrors.Perms (𝐔).withMirrors.readerCount
        (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)))
    (hμ : ∀ z, (μ z).2.2 = dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)
      ((𝐔).labelsToMirrors eb₀ (labP z).2.2))
    (tw : PlusTextTuple X r₀ t → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = v)
    (htw' : ∀ z, tw z = frontOfNums v (numsAt (N z) (fvp p))) (dom : PlusTextTuple X r₀ t → Prop)
    (hdom : ∀ z, dom z → ∃ ℓ, plusLab (runWs X Cp r₀) t.hE z = some ℓ) (c₀ : Fin (𝐌).blocks)
    (hexj : ∀ j c, ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (plusC1InnerKey X b p ρ (a := a) j c)) :
    C1InnerValsHyp (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) dom ρ a.1 a.2
        (fun z => c1KeyLab hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ))
          (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) harr (μ z) (tw z)
          (htw z))
        (fun z => c1KeyFill hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ))
          (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) harr (μ z))
        (plusC1InnerV X hid frZ dfl cq (words := words) r₀ t b p ρ) ∧
      C1InnerTopsHyp (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) dom ρ a.1 a.2
        (fun z => c1KeyLab hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ))
          (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) harr (μ z) (tw z)
          (htw z))
        (plusC1InnerTop X hid frZ dfl cq (words := words) r₀ t b p ρ c₀) := by
  -- the expressions
  have hE : (𝐔).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) eb₀) = dropReads (fun i
      => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) := toMirrors_dropReads (𝐔) (fun i => Q (i +
      (1 + Expr.arity ((𝐔).toMirrors eΛ)))) eb₀
  have hdec := arrOf_decode hw lw b _ harr
  have hfitE : BodyFits List.length b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ))))
      ((𝐔).toMirrors eb₀)) :=
    bodyFits_dropReads List.length b _ (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) (bodyFits_mapSig
        List.length _ _ _ b eb₀ hfit)
  have hlen := bodyDiscPaths_length List.length b _ hfitE
  have hb : DiscAt (𝐓𝐋𝐔).σ eb₀ (fun z => (labP z).2.2) rP (Evaluation.Odd.Record.Expr.comp eΛ eb₀) labP
      [Step.compR] [] (0 + (1 + Expr.arity eΛ)) rP := DiscAt.compR (DiscAt.here rP)
  have har : Expr.arity ((𝐔).toMirrors eΛ) = Expr.arity eΛ := Expr.arity_mapSig _ _ _ eΛ
  have hPb : ∀ i, (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) i = cq r₀ t (i + ((0 + (1 + Expr.arity eΛ))
      + oP)) := by
    intro i
    refine (hQ _).trans ?_
    congr 1
    rw [har]
    omega
  -- the disc `j` of the arrangement, on the expansion read down and then with mirrors
  have key : ∀ (j : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes) (c : Fin (𝐌).blocks)
      (z : PlusTextTuple X r₀ t) (ℓ : PlusTextLab X r₀ t), plusLab (runWs X Cp r₀) t.hE z = some ℓ →
      (plusKeyDiscSum X hid frZ dfl cq r₀ t (plusC1InnerKey X b p ρ j c) (words := words)).val ℓ =
          c1HoleRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ a.1 a.2
            (c1KeyLab hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ)) (dropReads (fun i => Q (i + (1 +
                Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
              harr (μ z) (tw z) (htw z))
            (c1KeyFill hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ)) (dropReads (fun i => Q (i + (1 +
                Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
              harr (μ z)) j c ∧
        plusKeyTopZ X (plusKeyDiscSum X hid frZ dfl cq (words := words)) (some ⟨r₀, t⟩) (plusC1InnerKey X b p ρ j c) ℓ =
          (holeGR (c1RItems (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) ρ a.1 a.2
            (c1KeyLab hw lw b (dropReads (fun i => Q (i + 1)) ((𝐔).toMirrors eΛ)) (dropReads (fun i => Q (i + (1 +
                Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
              harr (μ z) (tw z) (htw z)))).getD j 1 := by
    intro j c z ℓ hz
    set j' := Fin.cast (congrArg (fun p : Σ u v : List (Fin (𝐔).withMirrors.letters),
      C1Front (𝐔).withMirrors.signature u v => p.2.2.holes) hdec.symm).symm j with hj'
    set jE : Fin (c1FrontOf b ((𝐔).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ))))
        eb₀))).holes :=
      Fin.cast (congrArg (fun x => (c1FrontOf b x).holes) hE).symm j' with hjE
    have hsig := c1Front_sigma (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) b ρ hE
      (labelsToMirrors_dropLab (𝐔) (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) eb₀ (labP z).2.2)
          (frontOfNums v (numsAt (N z) (fvp p)))
      (frontOfNums_letters _ _) jE
    have hjlt : jE.1 < (bodyDiscPaths b).length := by
      exact lt_of_lt_of_eq j'.isLt hlen
    have hx : (bodyDiscPaths b)[jE.1]? = some (plusHolePath X b j.1) := by
      rw [List.getElem?_eq_getElem hjlt]
      change some _ = some ((bodyDiscPaths b).getD jE.1 _)
      rw [List.getD_eq_getElem _ _ hjlt]
    have hkey : plusC1InnerKey X b p ρ j c = ((plusHolePath X b j.1).1, p ++ Step.compR :: (plusHolePath X b j.1).2,
        (c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity
            ((𝐔).toMirrors eΛ)))) eb₀))) jE, c)) := by
      have hlift : c1FrontLifts (𝐓𝐋𝐔).σ ρ (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2 j =
          c1FrontLifts (𝐓𝐋𝐔).σ ρ (c1FrontOf b ((𝐔).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity
              ((𝐔).toMirrors eΛ)))) eb₀))) jE :=
        (c1FrontLifts_cast (𝐓𝐋𝐔).σ ρ hdec.symm j).trans hsig.1.symm
      unfold plusC1InnerKey
      rw [hlift]
    have hG := plusKeyDiscSum_c1_inner X hid frZ dfl cq (words := words) r₀ t b p hd eb₀ (fun z => (labP z).2.2) hb
      (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) hPb hfit leaf capV N fvp hfr hlook ρ jE (plusHolePath X
          b j.1) hx c (hkey ▸ hexj j c) hz
    have hL : c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ
        z).2.2 (tw z) (htw z) =
        c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
          (dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors
              eb₀ (labP z).2.2))
          (frontOfNums v (numsAt (N z) (fvp p))) (frontOfNums_letters _ _) := by
      rw [c1LocalOf_tw_eq b _ (μ z).2.2 (htw' z) (htw z) (frontOfNums_letters _ _), hμ z]
      rfl
    have hF : c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ
        z).2.2 =
        c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
          (dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors
              eb₀ (labP z).2.2)) := by
      rw [hμ z]
    have hR := c1FrontRows_cast (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ hdec.symm
      (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ z).2.2
          (tw z) (htw z))
      (c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ z).2.2) j
    have hT := c1FrontTops_cast hdec.symm (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors
        eΛ)))) ((𝐔).toMirrors eb₀)) (μ z).2.2 (tw z) (htw z)) j
    have hLF : ∀ c, c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity
        ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ z).2.2
            (tw z) (htw z))
        (c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ
            z).2.2) j' c =
        c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity
            ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
          (dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors
              eb₀ (labP z).2.2))
          (frontOfNums v (numsAt (N z) (fvp p))) (frontOfNums_letters _ _))
        (c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
          (dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors
              eb₀ (labP z).2.2))) j' c := fun c =>
      congrArg₂ (fun L F => c1FrontRows (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ _ L F j' c) hL hF
    have hLT : c1FrontTops (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ))))
        ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)) (μ z).2.2
            (tw z) (htw z)) j' =
        c1FrontTops (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀)))
        (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀))
          (dropLab (fun i => Q (i + (1 + Expr.arity ((𝐔).toMirrors eΛ)))) ((𝐔).toMirrors eb₀) ((𝐔).labelsToMirrors
              eb₀ (labP z).2.2))
          (frontOfNums v (numsAt (N z) (fvp p))) (frontOfNums_letters _ _)) j' :=
      congrArg (fun L => c1FrontTops _ L j') hL
    rw [hkey]
    refine ⟨?_, ?_⟩
    · refine hG.1.trans ((hsig.2.1 c).trans ?_)
      refine ((hLF c).symm.trans ?_)
      refine ((congrFun hR c).symm.trans ?_)
      exact (congrFun (congrFun (c1HoleRows_eq (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐡𝐫) ρ a.1 a.2 _ _) j) c).symm
    · refine hG.2.trans (hsig.2.2.trans ?_)
      refine hLT.symm.trans ?_
      refine hT.symm.trans ?_
      exact (holeGR_c1RItems (𝐓𝐋𝐔) (𝐡𝐫) ρ a.1 a.2 _ j).symm
  refine ⟨fun z hz j c => ?_, fun z hz j => ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := hdom z hz
    have h1 : plusC1InnerV X hid frZ dfl cq (words := words) r₀ t b p ρ j c z =
        (plusKeyDiscSum X hid frZ dfl cq r₀ t (plusC1InnerKey X b p ρ j c) (words := words)).val ℓ := by
      unfold plusC1InnerV
      rw [hℓ]
      rfl
    exact h1.trans (key j c z ℓ hℓ).1
  · obtain ⟨ℓ, hℓ⟩ := hdom z hz
    have h1 : plusC1InnerTop X hid frZ dfl cq (words := words) r₀ t b p ρ c₀ j z =
        plusKeyTopZ X (plusKeyDiscSum X hid frZ dfl cq (words := words)) (some ⟨r₀, t⟩)
          (plusC1InnerKey X b p ρ j c₀) ℓ := by
      unfold plusC1InnerTop
      rw [hℓ]
      rfl
    exact h1.trans (key j c₀ z ℓ hℓ).2

end SymPlGH.Paper.Section14Record
