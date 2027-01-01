module

public import SymPlGH.Paper.Section14DiscRestrict
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowReached
public import SymPlGH.Paper.Section14RecordPlusDatumForcedTwist
public import SymPlGH.Even.Direct.Route.RouteVisitPositions

/-!
# The labelling of the root of `D⁺` and its decorations (Lemma 14.55, 'Its value' and 'The map ρ')

The labelling of the root at a tuple `z` of `Inv` (`plusRootLab`) is the completion of the labels it prescribes
(`fillL`): at the coordinates of the variables of the text the labels named by `z` (`plusLab`), at every other reader
the name of its run (Lemma 14.47), the unit at every other coupon, identity and reader list, and at every composite and
juxtaposition the list its arms force (Lemma 13.17). Its restriction to a disc is the completion of the shifted
prescriptions at the right lift of the disc (`DiscAt.fillL`), and the kind of a label of a disc is the kind of its
coordinate in the root (`DiscAt.kindAt`).

* `plusDecorated_fillL`: **a completed labelling is decorated** when every coupon and every reader of it is: the
  composites and juxtapositions carry the lists forced by their arms, the identities and the reader lists `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite

/-! ## Completed labellings at a disc -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H} {G : Type} [Group G] {d : ℕ}
  {code : G ↪ Fin d} {readers : Fin n → ℕ} {hpos : ∀ a, 0 < readers a} {act : H → G → G} {Z : Type}

/-- **The restriction of a completed labelling to a disc is the completion of the shifted prescriptions** at the right
lift of the disc. -/
theorem DiscAt.fillL {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'} {r r' : H}
    {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step} {W : List (Fin n)}
    {o : ℕ} (h : DiscAt σ e' lab' r e lab p W o r') :
    ∀ pres : Z → ℕ → Option (Fin d), lab = (fun z => SymPlGH.Evaluation.Odd.Record.fillL σ code hpos act (pres z) r e) →
      lab' = fun z => SymPlGH.Evaluation.Odd.Record.fillL σ code hpos act (fun i => pres z (i + o)) r' e' := by
  induction h with
  | here r =>
      intro pres hl
      subst hl
      rfl
  | compL _ ih =>
      intro pres hl
      subst hl
      exact ih (fun z i => pres z (i + 1)) rfl
  | compR _ ih =>
      rename_i f g _ _ _ o _
      intro pres hl
      subst hl
      rw [ih (fun z i => pres z (i + (1 + Expr.arity f))) rfl]
      funext z
      congr 1
      funext i
      congr 1
      omega
  | tensL _ ih =>
      intro pres hl
      subst hl
      exact ih (fun z i => pres z (i + 1)) rfl
  | tensR _ ih =>
      rename_i f g _ _ _ o _
      intro pres hl
      subst hl
      rw [ih (fun z i => pres z (i + (1 + Expr.arity f))) rfl]
      funext z
      congr 1
      funext i
      congr 1
      omega

omit [Group G] in
/-- The labels of a disc are among the labels of the expression in which it stands. -/
theorem DiscAt.arity_le {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'} {r r' : H}
    {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step} {W : List (Fin n)}
    {o : ℕ} (h : DiscAt σ e' lab' r e lab p W o r') : o + Expr.arity e' ≤ Expr.arity e := by
  induction h with
  | here r => omega
  | compL _ ih => simp only [Expr.arity]; omega
  | compR _ ih => simp only [Expr.arity]; omega
  | tensL _ ih => simp only [Expr.arity]; omega
  | tensR _ ih => simp only [Expr.arity]; omega

omit [Group G] in
/-- **A coupon of a disc sits at its coordinate with its lift** among the coupons of the expression with their lifts. -/
theorem DiscAt.mem_couponLifts {k : Fin S.coupons} {lab' : Z → Expr.Labels G readers (Expr.coupon (S := S) k)}
    {r r' : H} {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step}
    {W : List (Fin n)} {o : ℕ} (h : DiscAt σ (Expr.coupon k) lab' r e lab p W o r') :
    (o, k, r') ∈ Expr.couponLifts σ r e := by
  induction h with
  | here r => simp [Expr.couponLifts]
  | compL _ ih => exact List.mem_append_left _ (List.mem_map_of_mem (f := fun t => (t.1 + 1, t.2)) ih)
  | compR _ ih =>
      rename_i f g _ _ _ o _
      exact List.mem_append_right _ (List.mem_map_of_mem (f := fun t => (t.1 + (1 + Expr.arity f), t.2)) ih)
  | tensL _ ih => exact List.mem_append_left _ (List.mem_map_of_mem (f := fun t => (t.1 + 1, t.2)) ih)
  | tensR _ ih =>
      rename_i f g _ _ _ o _
      exact List.mem_append_right _ (List.mem_map_of_mem (f := fun t => (t.1 + (1 + Expr.arity f), t.2)) ih)

variable (σ) in
/-- **The coupons off a set of coordinates are untwisted** (the coupons of list `1`, Lemma 14.20): every coupon of the
expression whose coordinate is not in the set has the same permutation on both words. -/
def ForcedOff : (ℕ → Prop) → ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | P, _, _, .coupon k => ¬ P 0 → Expr.Untwisted σ (Expr.coupon (S := S) k)
  | _, _, _, .id _ => True
  | _, _, _, .read _ => True
  | P, _, _, .comp f g => ForcedOff (fun i => P (i + 1)) f ∧ ForcedOff (fun i => P (i + (1 + Expr.arity f))) g
  | P, _, _, .tensor f g => ForcedOff (fun i => P (i + 1)) f ∧ ForcedOff (fun i => P (i + (1 + Expr.arity f))) g

omit [Group G] in
/-- The coupons off a larger set are untwisted when those off a smaller one are. -/
theorem ForcedOff.mono : ∀ {P Q : ℕ → Prop} {u v : List (Fin n)} (e : Expr S u v), (∀ i, P i → Q i) →
    ForcedOff σ P e → ForcedOff σ Q e
  | _, _, _, _, .coupon _, hPQ, h => fun hq => h (fun hp => hq (hPQ 0 hp))
  | _, _, _, _, .id _, _, h => h
  | _, _, _, _, .read _, _, h => h
  | _, _, _, _, .comp f g, hPQ, h => ⟨ForcedOff.mono f (fun _ => hPQ _) h.1, ForcedOff.mono g (fun _ => hPQ _) h.2⟩
  | _, _, _, _, .tensor f g, hPQ, h => ⟨ForcedOff.mono f (fun _ => hPQ _) h.1, ForcedOff.mono g (fun _ => hPQ _) h.2⟩

/-- Every coupon of an untwisted expression is untwisted, off every set. -/
theorem ForcedOff.of_untwisted : ∀ (P : ℕ → Prop) {u v : List (Fin n)} (e : Expr S u v), Expr.Untwisted σ e →
    ForcedOff σ P e
  | _, _, _, .coupon _, h => fun _ => h
  | _, _, _, .id _, _ => trivial
  | _, _, _, .read _, _ => trivial
  | _, _, _, .comp f g, h => ⟨ForcedOff.of_untwisted _ f h.1, ForcedOff.of_untwisted _ g h.2⟩
  | _, _, _, .tensor f g, h => ⟨ForcedOff.of_untwisted _ f h.1, ForcedOff.of_untwisted _ g h.2⟩

/-- A layer of readers has no coupon. -/
theorem forcedOff_readsOn (P : ℕ → Prop) : ∀ w : List (Fin n), ForcedOff σ P (readsOn (S := S) w)
  | [] => trivial
  | a :: w => by
      change ForcedOff σ P (Expr.tensor (Expr.read a) (readsOn (S := S) w))
      exact ⟨trivial, forcedOff_readsOn _ w⟩

omit [Group G] in
/-- Untwisted coupons off a set carry over along an equality of packed expressions. -/
theorem ForcedOff.of_sigma_eq {P : ℕ → Prop} {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'}
    (h : (⟨u, v, e⟩ : Σ u v, Expr S u v) = ⟨u', v', e'⟩) (he : ForcedOff σ P e) : ForcedOff σ P e' := by
  cases h
  exact he

omit [Group G] in
/-- **A coupon of a disc off the set is untwisted.** -/
theorem DiscAt.untwisted_of_forcedOff {k : Fin S.coupons}
    {lab' : Z → Expr.Labels G readers (Expr.coupon (S := S) k)} {r r' : H} {u v : List (Fin n)} {e : Expr S u v}
    {lab : Z → Expr.Labels G readers e} {p : List Step} {W : List (Fin n)} {o : ℕ}
    (h : DiscAt σ (Expr.coupon k) lab' r e lab p W o r') :
    ∀ P : ℕ → Prop, ForcedOff σ P e → ¬ P o → Expr.Untwisted σ (Expr.coupon (S := S) k) := by
  induction h with
  | here r => exact fun P hf ho => hf ho
  | compL _ ih => exact fun P hf ho => ih _ hf.1 ho
  | compR _ ih => exact fun P hf ho => ih _ hf.2 ho
  | tensL _ ih => exact fun P hf ho => ih _ hf.1 ho
  | tensR _ ih => exact fun P hf ho => ih _ hf.2 ho

end Generic

section Kinds

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (TL : LiftedLetters RD n H) {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {Z : Type}

/-- **The kind of a label of a disc at the lifts is the kind of its coordinate in the expression in which it stands.** -/
theorem DiscAt.kindAt {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'} {r r' : H}
    {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step} {W : List (Fin n)}
    {o : ℕ} (h : DiscAt TL.σ e' lab' r e lab p W o r') :
    ∀ j, j < Expr.arity e' → TL.kindAt r e (j + o) = TL.kindAt r' e' j := by
  induction h with
  | here r => intro j _; rfl
  | compL h ih =>
      rename_i f g _ _ _ o
      intro j hj
      have hb := DiscAt.arity_le h
      change TL.kindAt _ _ ((j + o) + 1) = _
      rw [TL.kindAt_comp_left _ _ _ _ (by omega)]
      exact ih j hj
  | compR h ih =>
      rename_i f g _ _ _ o
      intro j hj
      rw [show j + (o + (1 + Expr.arity f)) = (j + o + Expr.arity f) + 1 by omega,
        TL.kindAt_comp_right _ _ _ _ (by omega), Nat.add_sub_cancel]
      exact ih j hj
  | tensL h ih =>
      rename_i f g _ _ _ o
      intro j hj
      have hb := DiscAt.arity_le h
      change TL.kindAt _ _ ((j + o) + 1) = _
      rw [TL.kindAt_tensor_left _ _ _ _ (by omega)]
      exact ih j hj
  | tensR h ih =>
      rename_i f g _ _ _ o
      intro j hj
      rw [show j + (o + (1 + Expr.arity f)) = (j + o + Expr.arity f) + 1 by omega,
        TL.kindAt_tensor_right _ _ _ _ (by omega), Nat.add_sub_cancel]
      exact ih j hj

end Kinds

/-! ## Completed labellings of the expansion are decorated when their coupons and readers are -/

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

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth
/-- The completion of prescribed labels of the expansion. -/
local notation "𝐟𝐢𝐥𝐥" => SymPlGH.Evaluation.Odd.Record.fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex))
  (plusRD_readerCount_pos X R ex) (plusAct X R ex)

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

/-- **A completed labelling is decorated when every coupon and every reader of it is** (Section 14.10; Lemma 13.17):
a composite and a juxtaposition carry the lists forced by their arms at their lifts, an identity and the list of a
reader carry `1`. -/
theorem plusDecorated_fillL {S : CouponSignature (plusRD X R ex).letters} :
    ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v)
      (pres : 𝒵 → ℕ → Option (Fin (textLabelCount (plusTDatum X R ex)))),
      (∀ (k : Fin S.coupons) (lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.coupon (S := S) k))
          (p : List Step) (W : List (Fin (plusRD X R ex).letters)) (o : ℕ) (r' : Equiv.Perm (ClassVariant D DL DR C)),
          DiscAt (𝐓𝐋𝐔).σ (Expr.coupon k) lab' r e (fun z => 𝐟𝐢𝐥𝐥 (pres z) r e) p W o r' →
            PlusDecorated ws hE words dflt r' (Expr.coupon k) lab') →
      (∀ (a : Fin (plusRD X R ex).letters) (lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.read (S := S) a))
          (p : List Step) (W : List (Fin (plusRD X R ex).letters)) (o : ℕ) (r' : Equiv.Perm (ClassVariant D DL DR C)),
          DiscAt (𝐓𝐋𝐔).σ (Expr.read a) lab' r e (fun z => 𝐟𝐢𝐥𝐥 (pres z) r e) p W o r' →
            PlusDecorated ws hE words dflt r' (Expr.read a) lab') →
      PlusDecorated ws hE words dflt r e (fun z => 𝐟𝐢𝐥𝐥 (pres z) r e)
  | r, _, _, .coupon k, _, hc, _ => hc k _ [] [] 0 r (DiscAt.here r)
  | r, _, _, .read a, _, _, hrd => hrd a _ [] [] 0 r (DiscAt.here r)
  | _, _, _, .id _, _, _, _ => fun _ _ => rfl
  | r, _, _, .comp f g, pres, hc, hrd =>
      ⟨plusDecorated_fillL r f (fun z i => pres z (i + 1))
          (fun k lab' _ W _ r' h => hc k lab' _ W _ r' (DiscAt.compL h))
          (fun a lab' _ W _ r' h => hrd a lab' _ W _ r' (DiscAt.compL h)),
        plusDecorated_fillL r g (fun z i => pres z (i + (1 + Expr.arity f)))
          (fun k lab' _ W _ r' h => hc k lab' _ W _ r' (DiscAt.compR h))
          (fun a lab' _ W _ r' h => hrd a lab' _ W _ r' (DiscAt.compR h)),
        fun _ _ => rfl⟩
  | r, _, _, .tensor (v' := v') f g, pres, hc, hrd =>
      ⟨plusDecorated_fillL (leftLift (𝐓𝐋𝐔).σ v' r) f (fun z i => pres z (i + 1))
          (fun k lab' _ _ _ r' h => hc k lab' _ _ _ r' (DiscAt.tensL h))
          (fun a lab' _ _ _ r' h => hrd a lab' _ _ _ r' (DiscAt.tensL h)),
        plusDecorated_fillL r g (fun z i => pres z (i + (1 + Expr.arity f)))
          (fun k lab' _ W _ r' h => hc k lab' _ W _ r' (DiscAt.tensR h))
          (fun a lab' _ W _ r' h => hrd a lab' _ W _ r' (DiscAt.tensR h)),
        fun _ _ => rfl⟩


/-- **The coupons of the expansion off the coordinates of its variables are untwisted** (Section 14.10): they are the
coupons of the table entries, of the read cups and of the caps of words, which are untwisted (Lemma 13.17). -/
theorem plusX_forcedOff (ws : WordProgram) (c : CExpr (plusRD X R ex).signature) :
    ∀ {u v : List (Fin (plusRD X R ex).letters)} {e : OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (plusX X R ex) ws c = some (⟨u, v, e⟩, ps) → ForcedOff (𝐓𝐋𝐔).σ (· ∈ ps) e := by
  induction c with
  | occ k =>
      intro u v e ps h
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact ForcedOff.of_sigma_eq h1 fun h0 => absurd (List.mem_singleton_self 0) h0
  | read a =>
      intro u v e ps h
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact ForcedOff.of_sigma_eq h1 trivial
  | table l s t =>
      intro u v e ps h
      exact ForcedOff.of_untwisted _ e (plusX_expandVars_untwisted X R ex ws (.table l s t) trivial h)
  | identity w =>
      intro u v e ps h
      exact ForcedOff.of_untwisted _ e (plusX_expandVars_untwisted X R ex ws (.identity w) trivial h)
  | cup w =>
      intro u v e ps h
      exact ForcedOff.of_untwisted _ e (plusX_expandVars_untwisted X R ex ws (.cup w) trivial h)
  | cap w =>
      intro u v e ps h
      exact ForcedOff.of_untwisted _ e (plusX_expandVars_untwisted X R ex ws (.cap w) trivial h)
  | select ls =>
      intro u v e ps h
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact ForcedOff.of_sigma_eq h1 (forcedOff_readsOn _ ls)
  | comp f g ihf ihg =>
      intro u v e ps h
      obtain ⟨u₀, v₀, w₀, e₁, e₂, pf, pg, hf, hg, hE', hps⟩ := expandVars_comp_inv h
      cases hE'
      subst hps
      refine ⟨(ihf hf).mono _ fun i hi => ?_, (ihg hg).mono _ fun i hi => ?_⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem hi)
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := (· + (1 + Expr.arity e₁))) hi)
  | tensor f g ihf ihg =>
      intro u v e ps h
      obtain ⟨u₀, v₀, u₂, v₂, e₁, e₂, pf, pg, hf, hg, hE', hps⟩ := expandVars_tensor_inv h
      cases hE'
      subst hps
      refine ⟨(ihf hf).mono _ fun i hi => ?_, (ihg hg).mono _ fun i hi => ?_⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem hi)
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := (· + (1 + Expr.arity e₁))) hi)

/-! ## The labelling of the root -/

section Root

attribute [local instance] Classical.propDecidable

variable (ws hE) in
/-- **The codes named by a tuple** at the variables of the text (`plusLab`), the unit off `Inv`. -/
def plusCodes (z : 𝒵) : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex)) :=
  (plusLab ws hE z).getD fun _ => textLabelCode (plusTDatum X R ex) 1

/-- On `Inv` the codes named by a tuple are the labels of the tuple. -/
theorem plusCodes_names {z : 𝒵} (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    PlusNames ws hE z (plusCodes ws hE z) := by
  obtain ⟨cz, hcz⟩ := plusLab_isSome ws hE words hz
  unfold plusCodes
  rw [hcz]
  exact (plusLab_eq_some_iff ws hE z cz).mp hcz

variable (ws hE) in
/-- **The prescribed labels of the root**: at the coordinate of a variable of the text its code, at every other reader
the code `hid z i` (the name of its run), none elsewhere. -/
def plusRootPres (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (z : 𝒵) (i : ℕ) :
    Option (Fin (textLabelCount (plusTDatum X R ex))) :=
  if h : ∃ j : Fin ps.length, ps.get j = i then some (plusCodes ws hE z (Classical.choose h))
  else if ∃ x, (𝐓𝐋𝐔).kindAt 1 E i = .reader x then some (hid z i) else none

variable (ws hE) in
/-- **The labelling of the root at a tuple** (Lemma 14.55, 'Its value'): the completion at the root lift `1` of the
labels named by the tuple at the variables of the text and of the names `hid` of the runs at the other readers. -/
def plusRootLab (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (z : 𝒵) :
    Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E :=
  𝐟𝐢𝐥𝐥 (plusRootPres ws hE hid z) 1 E

variable (ws hE words dflt) in
/-- **The names of the runs at the readers off the variables of the text** (Lemma 14.47, at the expansion): at every
reader coordinate of the root that is not a variable of the text, the code `hid z j` is, on `Inv`, a slot of the typed
reader of the coordinate whose global slot is the free label of a fixed word of the lists of the leaves at a fixed
start or slot. -/
def PlusHiddenNamed (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) : Prop :=
  ∀ (j : ℕ), j < Expr.arity E → j ∉ ps → ∀ x : Fin (plusTDatum X R ex).letters, (𝐓𝐋𝐔).kindAt 1 E j = .reader x →
    ∃ (W : FreeGroup ℕ) (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
        ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot),
      ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
        ∃ i : Fin ((plusTDatum X R ex).readerCount x), (hid z j).val = i.val ∧
          (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort x, (plusTDatum X R ex).readerSlot x i⟩ =
            (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt z

include hE in
/-- The coordinates of the variables of the text are distinct. -/
theorem ps_get_injective : Function.Injective ps.get := fun _ _ h =>
  (List.Nodup.get_inj_iff ((CExpr.expandVars_spec (plusX X R ex) ws c hE).1.imp ne_of_lt)).mp h

/-- At the coordinate of a variable the prescription is its code. -/
theorem plusRootPres_sel (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (z : 𝒵) (j : Fin ps.length) :
    plusRootPres ws hE hid z (ps.get j) = some (plusCodes ws hE z j) := by
  have h : ∃ j' : Fin ps.length, ps.get j' = ps.get j := ⟨j, rfl⟩
  unfold plusRootPres
  rw [dite_eq_left h, ps_get_injective (hE := hE) (Classical.choose_spec h)]

/-- Off the coordinates of the variables the prescription at a coupon is none. -/
theorem plusRootPres_perm (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (z : 𝒵) {i : ℕ}
    (hi : ¬ ∃ j : Fin ps.length, ps.get j = i) (hk : (𝐓𝐋𝐔).kindAt 1 E i = .perm) :
    plusRootPres ws hE hid z i = none := by
  unfold plusRootPres
  rw [dite_eq_right hi, ite_eq_right_iff]
  rintro ⟨x, hx⟩
  rw [hk] at hx
  cases hx

/-- Off the coordinates of the variables the prescription at a reader is the name of its run. -/
theorem plusRootPres_hidden (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (z : 𝒵) {i : ℕ}
    (hi : ¬ ∃ j : Fin ps.length, ps.get j = i) {x : Fin (plusTDatum X R ex).letters}
    (hk : (𝐓𝐋𝐔).kindAt 1 E i = .reader x) :
    plusRootPres ws hE hid z i = some (hid z i) := by
  unfold plusRootPres
  rw [dite_eq_right hi]
  split_ifs with h'
  · rfl
  · exact absurd ⟨x, hk⟩ h'

/-- A coordinate is a variable of the text exactly when it is listed. -/
theorem exists_get_iff_mem {i : ℕ} : (∃ j : Fin ps.length, ps.get j = i) ↔ i ∈ ps := by
  rw [List.mem_iff_get]

end Root

section Nodes

attribute [local instance] Classical.propDecidable

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-- **A coupon of the root off the variables of the text is decorated** (a coupon of list `1`): its label is `1` and,
being untwisted, its twist is `1` at its lift. -/
theorem plusRoot_coupon_forced (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (k : Fin (plusRD X R ex).signature.coupons)
    (lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.coupon (S := (plusRD X R ex).signature) k))
    {p : List Step} {W : List (Fin (plusRD X R ex).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (h : DiscAt (𝐓𝐋𝐔).σ (Expr.coupon k) lab' 1 E (plusRootLab ws hE hid) p W o r') (ho : o ∉ ps) :
    PlusDecorated ws hE words dflt r' (Expr.coupon k) lab' := by
  have hl := h.fillL (plusRootPres ws hE hid) rfl
  have hk : (𝐓𝐋𝐔).kindAt 1 E (0 + o) = .perm := DiscAt.kindAt (𝐓𝐋𝐔) h 0 (by simp [Expr.arity])
  rw [Nat.zero_add] at hk
  subst hl
  refine plusDecorated_coupon_one r' k _ (fun z _ => ?_)
    (untwisted_coupon_nodeTwist (h.untwisted_of_forcedOff _ (plusX_forcedOff ws c hE) ho) r')
  change ((plusRootPres ws hE hid z (0 + o)).map (decMember (textLabelCode (plusTDatum X R ex)))).getD 1 = 1
  rw [Nat.zero_add, plusRootPres_perm hid z (by rwa [exists_get_iff_mem]) hk]
  rfl

/-- **A reader of the root off the variables of the text is decorated by the name of its run.** -/
theorem plusRoot_read_hidden (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed ws hE words dflt hid) (a : Fin (plusRD X R ex).letters)
    (lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.read (S := (plusRD X R ex).signature) a))
    {p : List Step} {W : List (Fin (plusRD X R ex).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (h : DiscAt (𝐓𝐋𝐔).σ (Expr.read a) lab' 1 E (plusRootLab ws hE hid) p W o r') (ho : 1 + o ∉ ps) :
    PlusDecorated ws hE words dflt r' (Expr.read a) lab' := by
  have hl := h.fillL (plusRootPres ws hE hid) rfl
  have hk : (𝐓𝐋𝐔).kindAt 1 E (1 + o) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] r') a) :=
    DiscAt.kindAt (𝐓𝐋𝐔) h 1 (by simp [Expr.arity])
  have hb := DiscAt.arity_le h
  simp only [Expr.arity] at hb
  obtain ⟨W', s, hs⟩ := hh (1 + o) (by omega) ho _ hk
  subst hl
  refine ⟨fun z _ => rfl, W', s, fun z hz => ?_⟩
  obtain ⟨i, hi, hg⟩ := hs z hz
  rw [← hg]
  have hpres := plusRootPres_hidden (ws := ws) (hE := hE) hid z (by rwa [exists_get_iff_mem]) hk
  congr 3
  apply Fin.ext
  change (((plusRootPres ws hE hid z (1 + o)).map (decSlot (plusRD_readerCount_pos X R ex) a)).getD
    ⟨0, plusRD_readerCount_pos X R ex a⟩).val = i.val
  rw [hpres]
  have hlt : (hid z (1 + o)).val < (plusRD X R ex).readerCount a := by
    rw [hi, ← (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] r') a]
    exact i.isLt
  simp only [Option.map_some, Option.getD_some, decSlot, hlt, dite_true]
  exact hi

/-- The twists of the occurrences of the text. -/
local notation "𝐎𝐓" => plusOccTwist (plusX X R ex) ws hE
/-- The sort permutations of the twists of the occurrences. -/
local notation "𝐏𝐈" => fun g => plusPi X R ex (plusOccTwist (plusX X R ex) ws hE g)
/-- The permitted lists of the occurrences. -/
local notation "𝐆𝐆" => occPermitted (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE
  (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)

/-- **A reader of the root at a variable of the text is decorated** (Lemma 13.18, Lemma 14.21): its slot is the slot of
the code named by the tuple, whose global slot is the label of the start of its variable. -/
theorem plusRoot_read_text (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (a : Fin (plusRD X R ex).letters)
    (lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.read (S := (plusRD X R ex).signature) a))
    {p : List Step} {W : List (Fin (plusRD X R ex).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (h : DiscAt (𝐓𝐋𝐔).σ (Expr.read a) lab' 1 E (plusRootLab ws hE hid) p W o r') (j : Fin ps.length)
    (hj : ps.get j = 1 + o) :
    PlusDecorated ws hE words dflt r' (Expr.read a) lab' := by
  have hl := h.fillL (plusRootPres ws hE hid) rfl
  have hk : (𝐓𝐋𝐔).kindAt 1 E (1 + o) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] r') a) :=
    DiscAt.kindAt (𝐓𝐋𝐔) h 1 (by simp [Expr.arity])
  have hk' : (𝐓𝐋𝐔).kindAt 1 E (ps.getD j 0) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] r') a) := by
    rw [List.getD_eq_getElem _ _ j.isLt, ← List.get_eq_getElem, hj]
    exact hk
  obtain ⟨rv, hrv⟩ := textStarts_liftLeaf (𝐓𝐋𝐔) (plusX X R ex) ws hE (textLabelCode (plusTDatum X R ex)) (le_refl _)
    Finset.univ (plusTau X R ex) (𝐎𝐓) (𝐏𝐈) (fun g y => plusPi_spec X R ex _ y)
    (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐆𝐆) (fun _ => Finset.mem_univ _) words dflt
    (plusInv (le_refl _) (plusX X R ex) ws hE words) (plusCodes ws hE) (fun z hz => plusCodes_names hz)
    (fun z hz => hz) j.val j.isLt _ hk'
  subst hl
  refine ⟨fun z _ => rfl, 1, .inl rv, fun z hz => ?_⟩
  obtain ⟨is, hval, hst⟩ := hrv z hz
  have hv : (plusCodes ws hE z j).val = is.val := by
    rw [List.getElem?_ofFn] at hval
    simpa using hval
  unfold LiftedLetters.textStart at hst
  unfold TwistLayout.freeLabel
  rw [map_one, Equiv.Perm.one_apply, RecordDatum.sortFrame_label]
  erw [hst]
  apply Fin.ext
  change ((plusTDatum X R ex).globalSlot _).val = ((plusTDatum X R ex).globalSlot _).val
  congr 3
  apply Fin.ext
  change (((plusRootPres ws hE hid z (1 + o)).map (decSlot (plusRD_readerCount_pos X R ex) a)).getD
    ⟨0, plusRD_readerCount_pos X R ex a⟩).val = is.val
  rw [← hj, plusRootPres_sel hid z j]
  have hlt : (plusCodes ws hE z j).val < (plusRD X R ex).readerCount a := by
    rw [hv, ← (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] r') a]
    exact is.isLt
  simp only [Option.map_some, Option.getD_some, decSlot, hlt, dite_true]
  exact hv

/-- **A coupon of the root at a variable of the text is decorated** (Lemma 14.21): its stored list at its twist is the
list read by the layout of `Inv` at its occurrence, the one-letter word of its leaf. -/
theorem plusRoot_coupon_occ (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (k : Fin (plusRD X R ex).signature.coupons)
    (lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.coupon (S := (plusRD X R ex).signature) k))
    {p : List Step} {W : List (Fin (plusRD X R ex).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (h : DiscAt (𝐓𝐋𝐔).σ (Expr.coupon k) lab' 1 E (plusRootLab ws hE hid) p W o r') (j : Fin ps.length)
    (hj : ps.get j = o) :
    PlusDecorated ws hE words dflt r' (Expr.coupon k) lab' := by
  have hl := h.fillL (plusRootPres ws hE hid) rfl
  have hk : (𝐓𝐋𝐔).kindAt 1 E (0 + o) = .perm := DiscAt.kindAt (𝐓𝐋𝐔) h 0 (by simp [Expr.arity])
  rw [Nat.zero_add] at hk
  have hperm : (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE j) = .perm := by
    rw [← kindAt_val_eq_liftKindAt, CExpr.selectOf_apply, hj]
    exact hk
  set f := Fintype.equivFin ((𝐓𝐋𝐔).OccVar E (CExpr.selectOf (plusX X R ex) ws hE)) ⟨j, hperm⟩ with hfdef
  have hf : (𝐓𝐋𝐔).occIdx E (CExpr.selectOf (plusX X R ex) ws hE) f = j := by
    unfold LiftedLetters.occIdx
    rw [hfdef, Equiv.symm_apply_apply]
  have hmem := mem_couponLifts_occIdx (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) ws g hg) hE f
  rw [hf, CExpr.selectOf_apply, hj] at hmem
  have hu := Expr.couponLifts_unique (𝐓𝐋𝐔).σ 1 E _ h.mem_couponLifts _ hmem rfl
  simp only [Prod.mk.injEq, true_and] at hu
  obtain ⟨hk1, hr1⟩ := hu
  have htw : (𝐎𝐓) f = nodeTwist (𝐓𝐋𝐔).σ ((plusRD X R ex).signature.input k) ((plusRD X R ex).signature.output k) r' := by
    change occTwist (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE (plusML X R ex) f = _
    rw [occTwist_eq (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) ws g hg) hE (plusML X R ex) f, ← hk1, ← hr1]
  subst hl
  refine ⟨FreeGroup.of f.val, fun z hz => ?_⟩
  obtain ⟨pos, hR⟩ := textLayout_reads_occLabel (𝐓𝐋𝐔) (plusX X R ex) ws hE (plusTD_laws X R ex) (le_refl _)
    Finset.univ (plusTau X R ex) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐎𝐓) (𝐏𝐈)
    (fun g y => plusPi_spec X R ex _ y) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (𝐆𝐆)
    (fun _ => Finset.mem_univ _) words (textLabelCode (plusTDatum X R ex)) hz (plusCodes_names hz)
  obtain ⟨el, -⟩ := TwistLayout.decoded_eq_of_reads
    ((plusTDatum X R ex).sortFrame_label_injective (le_refl _) Finset.univ) dflt hR
  change plusStored X R ex (((plusRootPres ws hE hid z (0 + o)).map
    (decMember (textLabelCode (plusTDatum X R ex)))).getD 1) _ =
      FreeGroup.lift ((plusLayout (le_refl _) (plusX X R ex) ws hE words).leafOf
        ((plusLayout (le_refl _) (plusX X R ex) ws hE words).decodedLists z)) (FreeGroup.of f.val)
  rw [FreeGroup.lift_apply_of, el, Nat.zero_add, ← hj, plusRootPres_sel hid z j, ← htw]
  unfold TwistLayout.leafOf
  have hlt : (f : ℕ) < (plusLayout (le_refl _) (plusX X R ex) ws hE words).occurrences := by
    convert f.isLt using 1
    rfl
  rw [dite_eq_left hlt]
  change plusStored X R ex _ _ = plusStored X R ex _ _
  congr 1
  unfold occLabel
  convert_to _ = ((((List.ofFn (plusCodes ws hE z))[j.val]?).bind
    (Expr.decodePerm (textLabelCode (plusTDatum X R ex)))).getD 1) using 4
  · exact congrArg Fin.val hf
  rw [List.getElem?_ofFn]
  simp [decMember]

/-- **The labelling of the root is decorated** (Lemma 14.55, 'Its value' and 'The map ρ'), at the root lift `1`: its
occurrences carry the lists of their leaves, its coupons of list `1` the unit at the twist `1`, its readers at the
variables of the text the starts of their variables and its other readers the names of their runs; its composites and
juxtapositions carry the lists forced by their arms. -/
theorem plusRootLab_decorated (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed ws hE words dflt hid) :
    PlusDecorated ws hE words dflt 1 E (plusRootLab ws hE hid) := by
  refine plusDecorated_fillL 1 E (plusRootPres ws hE hid) (fun k lab' _ _ o _ h => ?_) (fun a lab' _ _ o _ h => ?_)
  · by_cases ho : o ∈ ps
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp ho
      exact plusRoot_coupon_occ hid k lab' h j hj
    · exact plusRoot_coupon_forced hid k lab' h ho
  · by_cases ho : 1 + o ∈ ps
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp ho
      exact plusRoot_read_text hid a lab' h j hj
    · exact plusRoot_read_hidden hid hh a lab' h ho

end Nodes

/-! ## The discs of the family of `D⁺` -/

section Discs

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (wsp : WordProgram)

set_option maxHeartbeats 2000000 in
/-- **Every disc of `D⁺` is decorated** (Lemma 14.55, the hypothesis on the labels of a disc): for the term `t` of the
root expanding to `E` and a part `t'` of `t` at a position `p`, the expansion of `t'` stands in `E` at `p`, with the
restriction of the labelling of the root, at the right lift `leftLift σ W 1` of its exterior word `W`, and this
restriction, read in the signature with mirrors, is decorated at that lift. -/
theorem plusDisc_decorated (t : Term Letter (Piece (plusDataAt X R ex)))
    (hE : CExpr.expandVars (plusX X R ex) (Cat.plusProgram wsp) (flatten Cat wsp t) = some (⟨[], [], E⟩, ps))
    (words : List GroupWordNode)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) (Cat.plusProgram wsp) hE words).starts) →
      Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X R ex) (Cat.plusProgram wsp) hE words).code s)))
    (hid : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
      (CExpr.selectOf (plusX X R ex) (Cat.plusProgram wsp) hE) j) → Fin (plusTDatum X R ex).slotWidth) → ℕ →
        Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed (Cat.plusProgram wsp) hE words dflt hid)
    {p : List Step} {t' : Term Letter (Piece (plusDataAt X R ex))} (hp : t.sub p = some t') :
    ∃ (u v : List (Fin (plusRD X R ex).letters)) (e' : OExpr (plusRD X R ex).signature u v) (ps' : List ℕ)
      (W : List (Fin (plusRD X R ex).letters)) (o : ℕ)
      (lab' : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
        (CExpr.selectOf (plusX X R ex) (Cat.plusProgram wsp) hE) j) → Fin (plusTDatum X R ex).slotWidth) →
          Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e'),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram wsp) (flatten Cat wsp t') = some (⟨u, v, e'⟩, ps') ∧
      DiscAt (𝐓𝐋𝐔).σ e' lab' 1 E (plusRootLab (Cat.plusProgram wsp) hE hid) p W o (leftLift (𝐓𝐋𝐔).σ W 1) ∧
      PlusDecorated (Cat.plusProgram wsp) hE words dflt (leftLift (𝐓𝐋𝐔).σ W 1) ((plusRD X R ex).toMirrors e')
        (fun z => (plusRD X R ex).labelsToMirrors e' (lab' z)) := by
  obtain ⟨u, v, e', ps', W, o, lab', h', hd⟩ :=
    exists_discAt Cat wsp (𝐓𝐋𝐔).σ p t t' hp 1 E ps (plusRootLab (Cat.plusProgram wsp) hE hid) hE
  exact ⟨u, v, e', ps', W, o, lab', h', hd,
    plusDecorated_toMirrors _ e' lab' (plusDecorated_discAt hd (plusRootLab_decorated hid hh))⟩

set_option maxHeartbeats 2000000 in
/-- **Every disc of the family of Lemma 14.43 is decorated when the codes at the hidden readers name runs** (Lemma
14.55): for a record with the properties of Lemma 14.43 at the disc `Δ` of its root, whose term expands to `E`, and codes
`hid` at the readers off the variables of the text naming runs, every disc `δ` of the family at its position `p`
expands to the subexpression of `E` at `p`, with the restriction of the labelling of the root, at the right lift
`leftLift σ W 1` of its exterior word, and this restriction, read in the signature with mirrors, is decorated. -/
theorem plusFamily_decorated_of_named {K : RecordKit} {m : ℕ} {r : Record} {root D' B : ℕ}
    {Δ : Disc Letter (Piece (plusDataAt X R ex))} (hCL : Record.CompositeLemma Cat K m r root D' B Δ)
    (hE : CExpr.expandVars (plusX X R ex) (Cat.plusProgram r.program)
      (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) = some (⟨[], [], E⟩, ps))
    (words : List GroupWordNode)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) (Cat.plusProgram r.program) hE words).starts) →
      Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X R ex) (Cat.plusProgram r.program) hE words).code s)))
    (hid : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
      (CExpr.selectOf (plusX X R ex) (Cat.plusProgram r.program) hE) j) → Fin (plusTDatum X R ex).slotWidth) → ℕ →
        Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed (Cat.plusProgram r.program) hE words dflt hid)
    {δ : Disc Letter (Piece (plusDataAt X R ex))} {p : List Step} (hδ : (δ, p) ∈ Δ.family) :
    ∃ (u v : List (Fin (plusRD X R ex).letters)) (e' : OExpr (plusRD X R ex).signature u v) (ps' : List ℕ)
      (W : List (Fin (plusRD X R ex).letters)) (o : ℕ)
      (lab' : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
        (CExpr.selectOf (plusX X R ex) (Cat.plusProgram r.program) hE) j) → Fin (plusTDatum X R ex).slotWidth) →
          Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e'),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram r.program)
        (flatten Cat r.program (δ.term (plusKinds Cat r.program))) = some (⟨u, v, e'⟩, ps') ∧
      DiscAt (𝐓𝐋𝐔).σ e' lab' 1 E (plusRootLab (Cat.plusProgram r.program) hE hid) p W o (leftLift (𝐓𝐋𝐔).σ W 1) ∧
      PlusDecorated (Cat.plusProgram r.program) hE words dflt (leftLift (𝐓𝐋𝐔).σ W 1)
        ((plusRD X R ex).toMirrors e') (fun z => (plusRD X R ex).labelsToMirrors e' (lab' z)) :=
  plusDisc_decorated Cat r.program _ hE words dflt hid hh (hCL.parts _ hδ).1

end Discs

end SymPlGH.Paper.Section14Record
