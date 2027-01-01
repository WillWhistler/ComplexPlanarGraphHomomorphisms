module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpSecSupp
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WalkSelPrefix

/-!
# The support of the rotations of a comparison on the sectors read off the cups, from the prefix states

See Lemmas 17.27 and 17.26.

A selection of the legs of a word along resolved label references gives the selection of the legs of the letters to be
rotated at the positions of the letters (`selI_of_walkSel`, `selI_congr_pos`). When the nonzero entries of the
decorated prefix state satisfy, at every leg, that the sector `εS` of its strand coordinate at the labels of its step
is the sector `rd` read off its resolved label reference at its left label (`walkSel_prefix_of_value` with `SecSel`),
and the cup cells read the sector of the letter leg of a cup as `rd` at the label one step back (`hgC`), the states of
the two rotations of the labelled four-copy expression are supported on the sectors read off the cups
(`qCmpSecSupp_of_walk`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

namespace Ribbon

section Select

variable {n : ℕ} {X : Type} (lt : X → Fin n) {dim : Fin n → ℕ}

/-- The selection holds when its condition holds at every position. -/
theorem selI_of_forall : ∀ (S : ℕ → ∀ x : X, Fin (dim (lt x)) → Prop) (Lx : List X) (r : List (Fin n))
    (y : WordIdx dim (Lx.map lt ++ r)), (∀ i x o, S i x o) → SelI lt S Lx r y
  | _, [], _, _, _ => trivial
  | S, _ :: l, r, (_, y), h => ⟨h 0 _ _, selI_of_forall (fun i => S (i + 1)) l r y fun i x o => h (i + 1) x o⟩

/-- **Selections that agree at the letters of their positions** select the same legs. -/
theorem selI_congr_pos : ∀ (S S' : ℕ → ∀ x : X, Fin (dim (lt x)) → Prop) (Lx : List X) (r : List (Fin n))
    (y : WordIdx dim (Lx.map lt ++ r)),
    (∀ (i : ℕ) (hi : i < Lx.length) (o : Fin (dim (lt (Lx[i]'hi)))), S i (Lx[i]'hi) o → S' i (Lx[i]'hi) o) →
    SelI lt S Lx r y → SelI lt S' Lx r y
  | _, _, [], _, _, _, _ => trivial
  | S, S', x :: l, r, (o, y), h, ⟨h0, hS⟩ =>
    ⟨h 0 (by simp) o h0, selI_congr_pos (fun i => S (i + 1)) (fun i => S' (i + 1)) l r y
      (fun i hi o' => h (i + 1) (by simp; omega) o') hS⟩

variable {D nC : ℕ} [NeZero D] [NeZero nC] {Gl : Type} [_root_.Group Gl] {J₀ : Type} [MulAction Gl J₀] (tS : Fin D → Gl)
  (cS : Fin nC → Gl) (Sel : ∀ x : Fin n, J₀ → LabVal D nC → Fin (dim x) → Prop)

/-- **A condition along resolved label references gives the selection at the positions of the letters**: at the
label left of each position and the resolved label reference of the position. -/
theorem selI_of_walkSel : ∀ (Lx : List X) (r : List (Fin n)) (l : J₀) (vs : List (LabVal D nC))
    (y : WordIdx dim (Lx.map lt ++ r)), WalkSel tS cS Sel l vs (Lx.map lt ++ r) y →
    SelI lt (fun i x o => i < vs.length → Sel (lt x) (wiresLabel tS cS l (vs.take i)) (vs.getD i labDflt) o) Lx r y
  | [], _, _, _, _, _ => trivial
  | x :: Lx, r, l, [], (o, y), _ =>
    selI_of_forall lt _ (x :: Lx) r (o, y) fun i _ _ hi => absurd hi (Nat.not_lt_zero _)
  | x :: Lx, r, l, v :: vs, (o, y), h => by
    obtain ⟨h0, hS⟩ : Sel (lt x) l v o ∧ WalkSel tS cS Sel (labStep tS cS v • l) vs (Lx.map lt ++ r) y := h
    refine ⟨fun _ => h0, ?_⟩
    have hrec := selI_of_walkSel Lx r _ vs y hS
    refine selI_congr_pos lt _ _ Lx r y (fun i _ o' h' hi => ?_) hrec
    simp only [List.take_succ_cons, wiresLabel_cons, List.getD_cons_succ, List.length_cons] at hi ⊢
    exact h' (by omega)

end Select

section CmpSecSuppOf

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → Gt)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {sd : ℕ} [NeZero sd] {s : Fin Tb.letters → ℕ}
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (μ : Fin Tb.letters → ℕ) {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd) {K : Type} [Field K]
  (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2)
  {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (hBflag : ∀ t k (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' → Bf t (k, r) = Bf t (k, r'))
  (σ : K →+* K) (hσ : ∀ z, σ (σ z) = z)
  (gC : Fin Tb.letters → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → Fin 2)
  (rd : Fin Tb.letters → LabVal D (1 + 2 * N) → J₀ → Fin 2) (cfg : ConfigRule N W)

/-- **The sector of a leg is the sector read off its label reference**: the sector `εS` of its strand coordinate at
the labels of its step is `rd` at its resolved label reference and its left label. -/
abbrev SecSel : ∀ x : Fin Tb.letters, J₀ → LabVal D (1 + 2 * N) → Fin (dQ x) → Prop :=
  fun x l v o => εS x l (labStep (tagSteps tagTr) (codeTrOf lineR) v • l) (spS x o).1 = rd x v l

include hBflag hσ in
/-- The coded copies reading the second tuple have the value of the decorated state at the local matrices of the label
after the wires of their context, whatever the cups. -/
theorem value_qCopyTK (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
      Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) K)
    (a b : Fin kt → Fin D) (x : J₀) (ctx : List (LabRef (1 + 2 * N))) {u v : List (Fin Tb.letters)}
    (P' : RefExprL (withReaders Tb.signature) (1 + 2 * N) u v) :
    PExpr.value dQ (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x)
        (qCopyE ρ (fun c => qPrependAtom ctx (qWhichAtom true c)) (qPrependWhich_fst ctx true) P') =
      PExpr.value dQ (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf b) (hsupp b)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (ctx.map (refLab (List.ofFn a, List.ofFn b))))) P' :=
  value_mapAtomsG (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x) _
    (qCouponCode (fun c => qPrependAtom ctx (qWhichAtom true c))) (qInpQ_coupon ρ _ (qPrependWhich_fst ctx true))
    (qOutQ_coupon ρ _ (qPrependWhich_fst ctx true))
    (fun c => eq_of_heq ((value_castP_heq (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b x) _ _ _).trans
    ((qCmpLocal_of (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (Bf := Bf) (hsupp := hsupp)
      (σ := σ) (cupQ := cupQ) (hBflag := hBflag) hσ a b).copyMT x ctx c))) P'

/-- **The selection at a rotation from the condition along the label references of the prefix state**: the legs of
`Mx`, their label references read at the second tuple, rotated after the context `base` and the bent legs, are
selected at the sectors read off their cups when the state satisfies `SecSel` along the label references of the
prefix from the label after the context. -/
theorem selI_qSecSel_of_walk
    (hgC : ∀ a' τc l v, gC a' τc l (revVal v) v = rd a' v (labStep (tagSteps tagTr) (codeTrOf lineR) (revVal v) • l))
    (a b : Fin kt → Fin D) (y : J₀) (base : List (LabRef (1 + 2 * N)))
    (Mx Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N))) (more rest : List (LabRef (1 + 2 * N)))
    (hM : Mx.map Prod.snd ++ more = (Lx ++ Ux).map Prod.snd) (Ms : List (LabRef (1 + 2 * N)))
    (hMs : Mx.map Prod.snd = Ms) (r₀ : List (Fin Tb.letters))
    (z : WordIdx dQ ((qWhichX true Mx).map (fun x => ρ.letter x.1) ++ r₀))
    (h : WalkSel (tagSteps tagTr) (codeTrOf lineR) (SecSel tagTr lineR μ spS εS rd)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) y
        ((base ++ bentLabs (Ms.map (whichLabRef true))).map (refLab (List.ofFn a, List.ofFn b))))
      ((((Lx ++ Ux).map Prod.snd) ++ rest).map (refLab (List.ofFn b, List.ofFn b)))
      ((qWhichX true Mx).map (fun x => ρ.letter x.1) ++ r₀) z) :
    SelI (fun x => ρ.letter x.1) (QSecSel ρ tagTr lineR μ spS εS gC a b y base
      (wiresEquiv (Λ := J₀) (tagSteps tagTr) (codeTrOf lineR)
        ((base ++ bentLabs (Ms.map (whichLabRef true))).map (refLab (List.ofFn a, List.ofFn b))))
      (((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))) (qWhichX true Mx))
      (qWhichX true Mx) r₀ z := by
  subst hMs
  have hSl : ((Mx.map Prod.snd).map (whichLabRef true)).length = Mx.length := by simp
  have hwhich : ∀ T : List (LabRef (1 + 2 * N)),
      (T.map (whichLabRef true)).map (refLab (List.ofFn a, List.ofFn b)) = T.map (refLab (List.ofFn b, List.ofFn b)) :=
    fun T => map_refLab_which (List.ofFn a, List.ofFn b) true T
  have hx : wiresLabel (tagSteps tagTr) (codeTrOf lineR) y
      ((base ++ bentLabs ((Mx.map Prod.snd).map (whichLabRef true))).map (refLab (List.ofFn a, List.ofFn b))) =
      wiresLabel (tagSteps tagTr) (codeTrOf lineR)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) y (base.map (refLab (List.ofFn a, List.ofFn b))))
        ((bentLabs ((Mx.map Prod.snd).map (whichLabRef true))).map (refLab (List.ofFn a, List.ofFn b))) := by
    rw [List.map_append, wiresLabel_append]
  have hW := selI_of_walkSel (fun x : CompiledLetter N × LabRef (1 + 2 * N) => ρ.letter x.1) (tagSteps tagTr)
    (codeTrOf lineR) (SecSel tagTr lineR μ spS εS rd) (qWhichX true Mx) r₀ _ _ z h
  refine selI_congr_pos _ _ _ _ _ z (fun i hi o hT => ?_) hW
  have hiM : i < Mx.length := by simpa using hi
  have hvlen : Mx.length ≤ (((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))).length := by
    have := congrArg List.length hM
    simp only [List.length_append, List.length_map] at this ⊢
    omega
  have htake : ∀ m, m ≤ (((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))).length →
      ((((Lx ++ Ux).map Prod.snd) ++ rest).map (refLab (List.ofFn b, List.ofFn b))).take m =
        (((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))).take m := fun m hm => by
    rw [List.map_append, List.take_append_of_le_length hm]
  have hvqtake : ∀ m, m ≤ Mx.length →
      (((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))).take m =
        ((((Mx.map Prod.snd).map (whichLabRef true))).take m).map (refLab (List.ofFn a, List.ofFn b)) :=
    fun m hm => by
      rw [← hM, List.map_append, List.take_append_of_le_length (by simp; omega), ← hwhich,
        List.map_take]
  have hSi : ((Mx.map Prod.snd).map (whichLabRef true))[i]'(by omega) = whichLabRef true (Mx[i]).2 := by simp
  have hxi2 : ((qWhichX true Mx)[i]).2 = whichLabRef true (Mx[i]).2 := by simp
  have hlenv : i < ((((Lx ++ Ux).map Prod.snd) ++ rest).map (refLab (List.ofFn b, List.ofFn b))).length := by
    simp only [List.length_map, List.length_append] at hvlen ⊢; omega
  have hgetD : ((((Lx ++ Ux).map Prod.snd) ++ rest).map (refLab (List.ofFn b, List.ofFn b))).getD i labDflt =
      refLab (List.ofFn a, List.ofFn b) (((Mx.map Prod.snd).map (whichLabRef true))[i]'(by omega)) := by
    have e := (htake (i + 1) (by omega)).trans (hvqtake (i + 1) (by omega))
    have hil : i < (((((Lx ++ Ux).map Prod.snd) ++ rest).map (refLab (List.ofFn b, List.ofFn b))).take
        (i + 1)).length := by
      rw [List.length_take]; omega
    have e2 := List.getElem_of_eq e hil
    simp only [List.getElem_take, List.getElem_map] at e2
    rw [List.getD_eq_getElem _ _ hlenv]
    simp only [List.getElem_map] at e2 ⊢
    rw [e2]
  obtain ⟨hl1, hl2⟩ := rot_labels (tagSteps tagTr) (codeTrOf lineR)
    (wiresLabel (tagSteps tagTr) (codeTrOf lineR) y (base.map (refLab (List.ofFn a, List.ofFn b))))
    ((Mx.map Prod.snd).map (whichLabRef true)) (List.ofFn a, List.ofFn b) i (by omega)
  have hTi := hT hlenv
  rw [hgetD, htake i (by omega), hvqtake i (by omega), hx, hl2] at hTi
  have hstep : ∀ (l : J₀) (v : LabVal D (1 + 2 * N)), labStep (tagSteps tagTr) (codeTrOf lineR) v •
      wiresLabel (tagSteps tagTr) (codeTrOf lineR) l [revVal v] = l := fun l v => by
    simp only [wiresLabel_cons, wiresLabel_nil, labStep_revVal, smul_inv_smul]
  dsimp only [SecSel] at hTi
  rw [hstep] at hTi
  show εS _ (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (wiresEquiv (tagSteps tagTr) (codeTrOf lineR)
      ((base ++ bentLabs ((Mx.map Prod.snd).map (whichLabRef true))).map (refLab (List.ofFn a, List.ofFn b))) y)
      ((((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))).take i))
    (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (wiresEquiv (tagSteps tagTr) (codeTrOf lineR)
      ((base ++ bentLabs ((Mx.map Prod.snd).map (whichLabRef true))).map (refLab (List.ofFn a, List.ofFn b))) y)
      ((((Lx ++ Ux).map Prod.snd).map (refLab (List.ofFn b, List.ofFn b))).take (i + 1)))
    (spS _ o).1 = qCupSecAt tagTr lineR gC (List.ofFn a, List.ofFn b) y (ρ.letter ((qWhichX true Mx)[i]).1)
      (qNoRefs, base ++ bentLabs (((qWhichX true Mx).drop (i + 1)).map Prod.snd),
        [revLab ((qWhichX true Mx)[i]).2, ((qWhichX true Mx)[i]).2])
  rw [wiresEquiv_apply, hx, hvqtake i (by omega), hvqtake (i + 1) (by omega), hl1, hl2]
  have hdrop : ((qWhichX true Mx).drop (i + 1)).map Prod.snd =
      ((Mx.map Prod.snd).map (whichLabRef true)).drop (i + 1) := by
    simp only [qWhichX, List.map_map, List.map_drop]
    rfl
  simp only [qCupSecAt, refConfigL, hdrop, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, List.map_append, wiresLabel_append, hxi2, refLab_revLab]
  rw [hgC, ← hSi]
  simp only [wiresLabel_cons, wiresLabel_nil] at hTi
  exact hTi

include hinj hBflag hσ in
/-- **The states of the rotations of a comparison of a decorated prefix state are supported on the sectors read off the
cups** (`QCmpSecSupp`) when the nonzero blocks of its atoms satisfy `SecSel` on their outputs (`RoleSel`, `ReadSel`) and
the cup cells read the sector of the letter leg of a cup as `rd` at the label one step back (`hgC`): `L U R` split
the word of the state with the letters of `L` and `U` paired with the label references of their positions. -/
theorem qCmpSecSupp_of_walk
    (hR : ∀ t : Fin kt → Fin D, RoleSel ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t)
      (SecSel tagTr lineR μ spS εS rd))
    (hRd : ∀ t : Fin kt → Fin D, ReadSel ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t)
      (SecSel tagTr lineR μ spS εS rd))
    (hgC : ∀ a' τc l v, gC a' τc l (revVal v) v = rd a' v (labStep (tagSteps tagTr) (codeTrOf lineR) (revVal v) • l))
    (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩)
    (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N))) (r : List (CompiledLetter N))
    (hsplit : w = Lx.map Prod.fst ++ Ux.map Prod.fst ++ r) (rest : List (LabRef (1 + 2 * N)))
    (hls : (layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
      [codeLab unitTrCode] 0).2.2.1 = (Lx ++ Ux).map Prod.snd ++ rest)
    (a b : Fin kt → Fin D) (y : J₀) :
    QCmpSecSupp ρ roleOf tagTr lineR hsd μ spS crd εS Bf hsupp σ gC a b y Lx Ux r
      (castP rfl (congrArg (List.map ρ.letter) hsplit)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · simp only [value_castP, Matrix.submatrix_apply, Equiv.cast_apply] at hz
    rw [value_qCopyTK ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ] at hz
    simp only [value_castP, Matrix.submatrix_apply, Equiv.cast_apply] at hz
    have hW := walkSel_prefix_of_value ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf b) (hsupp b) _ hinj cfg
      (SecSel tagTr lineR μ spS εS rd) (hR b) (hRd b) groups j eb hb _ hz
    rw [hls, walkSel_cast, walkSel_cast] at hW
    all_goals first
      | exact selI_qSecSel_of_walk ρ tagTr lineR μ spS εS gC rd hgC a b y _ Lx Lx Ux (Ux.map Prod.snd) rest
          (List.map_append ..).symm _ rfl _ z hW
      | (rw [map_qWhichX]; simp)
      | rw [hsplit]
  · simp only [value_castP, Matrix.submatrix_apply, Equiv.cast_apply] at hz
    rw [value_qCopyTK ρ roleOf tagTr lineR Bf hsupp hBflag σ hσ] at hz
    simp only [value_castP, Matrix.submatrix_apply, Equiv.cast_apply] at hz
    have hW := walkSel_prefix_of_value ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf b) (hsupp b) _ hinj cfg
      (SecSel tagTr lineR μ spS εS rd) (hR b) (hRd b) groups j eb hb _ hz
    rw [hls, walkSel_cast, walkSel_cast] at hW
    all_goals first
      | exact selI_qSecSel_of_walk ρ tagTr lineR μ spS εS gC rd hgC a b y _ (Lx ++ Ux) Lx Ux [] rest
          (List.append_nil _) _ (List.map_append ..) _ z hW
      | (rw [map_qWhichX]; simp)
      | rw [hsplit]

end CmpSecSuppOf

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
