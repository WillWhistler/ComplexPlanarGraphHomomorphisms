module

public import SymPlGH.Paper.Section14PlusDiscC1Arr
public import SymPlGH.Paper.Section14PlusDiscC1KeyData
public import SymPlGH.Paper.Section14PlusDiscC1Key
public import SymPlGH.Paper.Section14PlusDiscHvalDrop

/-!
# The value of a key of Rule 1 of `D⁺` at the code of its body (Lemma 14.50, in the proof of Lemma 14.36)

The value of a disc (C1) of `D⁺`, read with mirrors, with the readers at a set `Q` of coordinates replaced by identities
(`plusDisc_rule1_dropM`), is `Λ_𝐥` on the arrangement of the code of its body (`plusC1_hval`): the code exists
(`plus_arrOf_some`, and the code survives the replacement of readers, `arrOf_dropReads`), and `Λ_𝐥` on the arrangement
of the body is `Λ_𝐥` on the decoded arrangement (`rule1Lam_decode_transport`). This is the fact `hval` of
`C1KeyFacts` at the data `c1KeyLam`, `c1KeyMuLam`, `c1KeyTop`, `c1KeyLab`, `c1KeyFill`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite (Body Disc)
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- A juxtaposition of identities has no readers to replace. -/
theorem dropReads_of_idCode : ∀ {u v : List (Fin n)} (e : Expr S u v) {ws : List (List (Fin n))},
    idCode e = some ws → ∀ P : ℕ → Bool, dropReads P e = e
  | _, _, .id _, _, _, _ => rfl
  | _, _, .tensor e₁ e₂, _, h, P => by
      cases e₁ with
      | id w =>
          simp only [idCode, Option.map_eq_some_iff] at h
          obtain ⟨ws', h', -⟩ := h
          change Expr.tensor _ (dropReads _ e₂) = _
          rw [dropReads_of_idCode e₂ h']
          rfl
      | coupon _ => simp [idCode] at h
      | read _ => simp [idCode] at h
      | comp _ _ => simp [idCode] at h
      | tensor _ _ => simp [idCode] at h
  | _, _, .coupon _, _, h, _ => by simp [idCode] at h
  | _, _, .read _, _, h, _ => by simp [idCode] at h
  | _, _, .comp _ _, _, h, _ => by simp [idCode] at h

variable {W A : Type} (hw : Disc W A → List (Fin n) × List (Fin n)) (lw : List W → List (Fin n))

/-- **The code of the arrangement of a body survives the replacement of readers.** -/
theorem arrOf_dropReads : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v) {a : ArrCode n},
    arrOf hw lw b e = some a → ∀ P : ℕ → Bool, arrOf hw lw b (dropReads P e) = some a
  | .nil, _, _, e, a, h, P => by
      simp only [arrOf, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      change (idCode (dropReads P e)).map _ = _
      rw [dropReads_of_idCode e ht, ht]
      rfl
  | .disc d r, _, _, .tensor e₁ e₂, a, h, P => by
      simp only [arrOf, Option.map_eq_some_iff] at h
      obtain ⟨a', ha', rfl⟩ := h
      change (arrOf hw lw r (dropReads _ e₂)).map _ = _
      rw [arrOf_dropReads r e₂ ha']
      rfl
  | .leg w r, _, _, .tensor e₁ e₂, a, h, P => by
      simp only [arrOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨ws, hws, a', ha', rfl⟩ := h
      change (idCode (dropReads _ e₁)).bind (fun ws' => (arrOf hw lw r (dropReads _ e₂)).map _) = _
      rw [dropReads_of_idCode e₁ hws, hws, arrOf_dropReads r e₂ ha']
      rfl
  | .disc _ _, _, _, .coupon _, _, h, _ => by simp [arrOf] at h
  | .disc _ _, _, _, .id _, _, h, _ => by simp [arrOf] at h
  | .disc _ _, _, _, .read _, _, h, _ => by simp [arrOf] at h
  | .disc _ _, _, _, .comp _ _, _, h, _ => by simp [arrOf] at h
  | .leg _ _, _, _, .coupon _, _, h, _ => by simp [arrOf] at h
  | .leg _ _, _, _, .id _, _, h, _ => by simp [arrOf] at h
  | .leg _ _, _, _, .read _, _, h, _ => by simp [arrOf] at h
  | .leg _ _, _, _, .comp _ _, _, h, _ => by simp [arrOf] at h

end Generic

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

/-- **`Λ_𝐥` on an arrangement is `Λ_𝐥` on an equal arrangement**, with the local tensor, its labels, the local labels
and the filling read along the equality. -/
theorem rule1Lam_decode_transport {D : Σ w v : List (Fin n), C1Front S w v} {u w v : List (Fin n)}
    {F : C1Front S w v} (hD : D = ⟨w, v, F⟩) (ρ : H) (c : Fin M.blocks) (eΛ : Expr S u w)
    (μΛ : Expr.Labels R.Perms readers eΛ) (k : R.Perms) (lab : F.Local readers R.Perms)
    (x : F.Filling readers R.Perms) :
    rule1Lam ML T mat A readers hreaders act ρ c (castOut (congrArg Sigma.fst hD).symm eΛ)
        (castOutLab (congrArg Sigma.fst hD).symm eΛ μΛ) k D.2.2
        (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers R.Perms) hD.symm) lab)
        (c1Vals ML T mat A readers hreaders ρ c D.2.2
          (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers R.Perms) hD.symm) lab)
          (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Filling readers R.Perms) hD.symm)
            x)) =
      rule1Lam ML T mat A readers hreaders act ρ c eΛ μΛ k F lab (c1Vals ML T mat A readers hreaders ρ c F lab x) := by
  subst hD
  rfl

end Lifted

section Plus

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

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
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

set_option maxHeartbeats 4000000 in
/-- **The value of a disc (C1) of `D⁺` at the code of its body** (the fact `hval` of `C1KeyFacts`, Lemma 14.50): let the
term of the disc `.local p (some l) b` expand to `e'`, with a front of numbered letters and the legs of `b` on listed
letters. Then `e' = comp eΛ eb`, and for every set `Q` of coordinates the arrangement of `b` on `eb` read with mirrors,
with the readers at `Q` replaced, has a code `a`; at every right offset, station, labelling `μ` and numbers `tw` of the
front, the value of the disc on `dropReads Q (toMirrors e')` is `Λ_𝐥` on the decoded arrangement at the data of the
code (`c1KeyLam`, `c1KeyMuLam`, `c1KeyTop`, `c1KeyLab`, `c1KeyFill`). -/
theorem plusC1_hval (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) {u v : List (Fin (plusRD X R ex).letters)}
    {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.local p (some l) b).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps'))
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) (hlegs : Body.LegsListed Cat b)
    (hw : Disc Letter (Section14Composite.Piece (plusDataAt X R ex)) →
      List (Fin (plusRD X R ex).letters) × List (Fin (plusRD X R ex).letters))
    (lw : List Letter → List (Fin (plusRD X R ex).letters)) :
    ∃ (w : List (Fin (plusRD X R ex).letters)) (eΛ : OExpr (plusRD X R ex).signature u w)
      (eb : OExpr (plusRD X R ex).signature w v),
      e' = Expr.comp eΛ eb ∧ ∀ Q : ℕ → Bool, ∃ (a : ArrCode (plusRD X R ex).letters)
        (harr : arrOf hw lw b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
          ((plusRD X R ex).toMirrors eb)) = some a),
        ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
          (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))))
          (tw : TSel (𝐫𝐝)) (htw : tw.letters = v),
          stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
              (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))) μ tw htw c =
            rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
              (c1KeyLam hw lw b (dropReads (fun i => Q (i + 1)) ((plusRD X R ex).toMirrors eΛ)) _ harr)
              (c1KeyMuLam hw lw b _ _ harr μ) (c1KeyTop _ _ μ) (decodeArr _ a.1 a.2).2.2
              (c1KeyLab hw lw b _ _ harr μ tw htw)
              (c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c (decodeArr _ a.1 a.2).2.2
                (c1KeyLab hw lw b _ _ harr μ tw htw) (c1KeyFill hw lw b _ _ harr μ)) := by
  obtain ⟨w, eΛ, eb, pΛ, pb, -, hb, he', h⟩ := plusDisc_rule1_dropM X R ex Cat ws p l b he hfront
  refine ⟨w, eΛ, eb, he', fun Q => ?_⟩
  obtain ⟨a, ha⟩ := plus_arrOf_some Cat ws hw lw b hb hlegs
  have harr := arrOf_dropReads hw lw b _ ha (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
  refine ⟨a, harr, fun ρ c μ tw htw => ?_⟩
  rw [h Q ρ c μ tw htw]
  exact (rule1Lam_decode_transport (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex)
    (arrOf_decode hw lw b _ harr) ρ c _ μ.2.1 μ.1 _ _).symm

set_option maxHeartbeats 8000000 in
/-- **The facts `hgiven` and `hstep` at a key of Rule 1 of `D⁺`** (Lemma 14.50, in the proof of Lemma 14.36): at a disc
(C1) of `D⁺` as in `plusC1_hval`, for every set `Q` of coordinates and the code `a` of its body, at a right offset `ρ`,
a station `c`, labellings `μ z` and front numbers `tw z` at the points `z` of a domain, with the value
`val z = stationRow ρ (dropReads Q (toMirrors e')) (μ z) (tw z) c`: given the values, top labels and codes of the keys of
the discs of the body, the decoding of the local data from the local label `loc z` and the condition read off it (the
facts `C1InnerValsHyp`, `C1InnerTopsHyp`, `C1DecodeHyp`, `C1CondIffHyp` and the facts of the codes), the set of the
nonzero values is the union of the pieces `c1KeyPieces` (`hgiven`), and every nonzero value is a nonzero multiple of the
direction of the line computed by the chain `c1ChainLine` from the codes of all the candidate keys inside (`hstep`). -/
theorem plusC1Key_pieces_step (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) {u v : List (Fin (plusRD X R ex).letters)}
    {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.local p (some l) b).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps'))
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) (hlegs : Body.LegsListed Cat b)
    (hw : Disc Letter (Section14Composite.Piece (plusDataAt X R ex)) →
      List (Fin (plusRD X R ex).letters) × List (Fin (plusRD X R ex).letters))
    (lw : List Letter → List (Fin (plusRD X R ex).letters)) :
    ∃ (w : List (Fin (plusRD X R ex).letters)) (eΛ : OExpr (plusRD X R ex).signature u w)
      (eb : OExpr (plusRD X R ex).signature w v),
      e' = Expr.comp eΛ eb ∧ ∀ Q : ℕ → Bool, ∃ (a : ArrCode (plusRD X R ex).letters)
        (harr : arrOf hw lw b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
          ((plusRD X R ex).toMirrors eb)) = some a),
        ∀ {r : ℕ} [NeZero r] (dir : Fin r → (plusML X R ex).PRow) (topC : Fin r → (plusTDatum X R ex).Perms)
          (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks) {Λs : Type} [Fintype Λs]
          (μΛF : Λs → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
            (c1KeyLam hw lw b (dropReads (fun i => Q (i + 1)) ((plusRD X R ex).toMirrors eΛ)) _ harr))
          (itemsL : Λs → List (C1RItem (plusRD X R ex).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝)
            (Equiv.Perm (ClassVariant D DL DR C)) (plusML X R ex).blocks))
          (tailL : Λs → C1RTail (plusRD X R ex).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝))
          (condOf : Λs → (Fin (decodeArr (plusRD X R ex).withMirrors.signature a.1 a.2).2.2.holes → Fin r) → Prop)
          {Z : Type} (dom : Z → Prop)
          (μ : Z → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))))
          (tw : Z → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = v) (loc : Z → Λs)
          (innerV : Fin (decodeArr (plusRD X R ex).withMirrors.signature a.1 a.2).2.2.holes → Fin (plusML X R ex).blocks →
            Z → (plusML X R ex).PRow)
          (innerTop : Fin (decodeArr (plusRD X R ex).withMirrors.signature a.1 a.2).2.2.holes → Z →
            (plusTDatum X R ex).Perms)
          (code : Fin (decodeArr (plusRD X R ex).withMirrors.signature a.1 a.2).2.2.holes → Fin (plusML X R ex).blocks →
            Z → Fin r),
          C1InnerValsHyp (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐡𝐫) dom ρ a.1 a.2
            (fun z => c1KeyLab hw lw b _ _ harr (μ z) (tw z) (htw z)) (fun z => c1KeyFill hw lw b _ _ harr (μ z))
            innerV →
          C1InnerTopsHyp (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) dom ρ a.1 a.2
            (fun z => c1KeyLab hw lw b _ _ harr (μ z) (tw z) (htw z)) innerTop →
          (∀ z, dom z → ∀ j b', innerV j b' z ≠ 0 → topC (code j b' z) = innerTop j z) →
          (∀ z, dom z → ∀ j b', innerV j b' z ≠ 0 → ∃ a' : (routeLetters X).K.K, a' ≠ 0 ∧
            innerV j b' z = a' • dir (code j b' z)) →
          C1DecodeHyp (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) dom ρ a.1 a.2 _ (fun z => c1KeyMuLam hw lw b _ _ harr (μ z))
            (fun z => c1KeyLab hw lw b _ _ harr (μ z) (tw z) (htw z)) loc μΛF itemsL tailL →
          C1CondIffHyp (laws := plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐡𝐫) (plusAct X R ex) dom ρ c a.1 a.2 _
            (fun z => c1KeyMuLam hw lw b _ _ harr (μ z)) (fun z => c1KeyTop _ _ (μ z))
            (fun z => c1KeyLab hw lw b _ _ harr (μ z) (tw z) (htw z)) loc condOf innerV code →
          (∀ (Rl : ℕ → Z → Prop) (idxL : Λs → ℕ)
              (idxD : Fin (decodeArr (plusRD X R ex).withMirrors.signature a.1 a.2).2.2.holes →
                Fin (plusML X R ex).blocks → Fin r → ℕ),
            (∀ l' z, Rl (idxL l') z ↔ dom z ∧ loc z = l') →
            (∀ j b' κ z, Rl (idxD j b' κ) z ↔ dom z ∧ innerV j b' z ≠ 0 ∧ code j b' z = κ) → ∀ z,
              (dom z ∧ stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
                  (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))) (μ z) (tw z) (htw z) c ≠ 0) ↔
                dom z ∧ ∃ pc ∈ c1KeyPieces (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐡𝐫) (plusAct X R ex) dir topC
                  ρ c a.1 a.2 _ μΛF itemsL tailL condOf idxL idxD, ∀ i ∈ pc.2, Rl i z) ∧
          ((∀ z, dom z → lineDir (routeLetters X).K.K (stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝)
              (𝐡𝐫) ρ (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))) (μ z) (tw z) (htw z) c) ∈
                Set.range dir) →
            ∀ z, dom z → stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
                (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))) (μ z) (tw z) (htw z) c ≠ 0 →
              ∃ a' : (routeLetters X).K.K, a' ≠ 0 ∧
                stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
                  (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))) (μ z) (tw z) (htw z) c =
                a' • dir (c1ChainLine (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐡𝐫) (plusAct X R ex) dir topC ρ c
                  a.1 a.2 _ μΛF itemsL tailL condOf (loc z) fun j b' => code j b' z)) := by
  obtain ⟨w, eΛ, eb, he', hQ⟩ := plusC1_hval X R ex Cat ws p l b he hfront hlegs hw lw
  refine ⟨w, eΛ, eb, he', fun Q => ?_⟩
  obtain ⟨a, harr, hval⟩ := hQ Q
  refine ⟨a, harr, ?_⟩
  intro r _ dir topC ρ c Λs _ μΛF itemsL tailL condOf Z dom μ tw htw loc innerV innerTop code hinner htops htopc
    hcode hdec hcond
  have F : C1KeyFacts (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐡𝐫) (plusAct X R ex) dir topC ρ c a.1 a.2 _
      μΛF itemsL tailL condOf dom
      (fun z => stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
        (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))) (μ z) (tw z) (htw z) c)
      (fun z => c1KeyMuLam hw lw b _ _ harr (μ z)) (fun z => c1KeyTop _ _ (μ z))
      (fun z => c1KeyLab hw lw b _ _ harr (μ z) (tw z) (htw z)) (fun z => c1KeyFill hw lw b _ _ harr (μ z))
      loc innerV innerTop code :=
    ⟨fun z _ => hval ρ c (μ z) (tw z) (htw z), hinner, htops, htopc, hcode, hdec, hcond⟩
  exact ⟨fun Rl idxL idxD hL hD z => F.pieces Rl idxL idxD hL hD z,
    fun hrange z hz hne => (F.step hrange hz hne).2⟩

end Plus

end SymPlGH.Paper.Section14Record
