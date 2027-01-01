module
public import SymPlGH.Paper.Section14PlusGateParts
public import SymPlGH.Paper.Section14PlusWrapCrossDropKind
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S S' : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ}


variable {G : Type} [One G]

theorem labOne_readDropKLab (P : Fin n → Bool) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      LabOne e ℓ → LabOne (readDropK P e) (readDropKLab P e ℓ)
  | _, _, .coupon _, _, h => h
  | _, _, .id _, _, h => h
  | _, _, .read a, ℓ, h => by
    change LabOne (readOrId (S := S) (P a) a) (readOrIdLab (P a) a ℓ)
    generalize P a = b
    cases b <;> exact h
  | _, _, .comp f g, _, h => ⟨h.1, labOne_readDropKLab P f _ h.2.1, labOne_readDropKLab P g _ h.2.2⟩
  | _, _, .tensor f g, _, h => ⟨h.1, labOne_readDropKLab P f _ h.2.1, labOne_readDropKLab P g _ h.2.2⟩

theorem labOne_unique_of_noReads {u v : List (Fin n)} {e : Expr S u v} {ℓ ℓ' : Expr.Labels G readers e}
    (hn : readSlots e = []) (h : LabOne e ℓ) (h' : LabOne e ℓ') : ℓ = ℓ' := by
  apply labOne_eq_of_readSlots _ _ _ h h'
  intro i hi
  rw [hn] at hi
  exact absurd hi List.not_mem_nil

theorem labOne_heq_of_layerReads {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'}
    {ℓ : Expr.Labels G readers e} {ℓ' : Expr.Labels G readers e'} {ns : ℕ → ℕ}
    (he : (⟨u,v,e⟩ : Σ a b, Expr S a b) = ⟨u',v',e'⟩)
    (h : LabOne e ℓ) (h' : LabOne e' ℓ') (hr : LayerReads ns e ℓ) (hr' : LayerReads ns e' ℓ') :
    HEq ℓ ℓ' := by
  cases he
  exact heq_of_eq (labOne_eq_of_layerReads h h' hr hr')

omit [One G] in
theorem layerReads_of_heq {u v : List (Fin n)} {e e' : Expr S u v}
    {ℓ : Expr.Labels G readers e} {ℓ' : Expr.Labels G readers e'} {ns : ℕ → ℕ}
    (he : e = e') (hl : HEq ℓ ℓ') (hr : LayerReads ns e ℓ) : LayerReads ns e' ℓ' := by
  subst he
  cases hl
  exact hr

private theorem labOne_uncast {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S' a b)
    (ℓ : Expr.Labels G readers e)
    (h : LabOne (hb ▸ ha ▸ e : Expr S' u v) (cast (Expr.labels_cast G readers ha hb e).symm ℓ)) :
    LabOne e ℓ := by
  subst ha hb
  exact h

variable (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

theorem labOne_of_labelsMap :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      LabOne (Expr.mapSig f hin hout e) (Expr.labelsMap G readers f hin hout e ℓ) → LabOne e ℓ
  | _, _, .coupon k, g, h => labOne_uncast (hin k) (hout k) (Expr.coupon (f k)) g h
  | _, _, .id _, _, h => h
  | _, _, .read _, _, h => h
  | _, _, .comp a b, _, h => ⟨h.1, labOne_of_labelsMap a _ h.2.1, labOne_of_labelsMap b _ h.2.2⟩
  | _, _, .tensor a b, _, h => ⟨h.1, labOne_of_labelsMap a _ h.2.1, labOne_of_labelsMap b _ h.2.2⟩

theorem labOne_mappedDrop {u v : List (Fin n)} (P : Fin n → Bool)
    (e : Expr S u v) (ℓ : Expr.Labels G readers e) (h : LabOne e ℓ) :
    LabOne _ (Expr.labelsMap G readers f hin hout _ (readDropKLab P e ℓ)) :=
  labOne_labelsMap f hin hout _ _ (labOne_readDropKLab P e ℓ h)

omit [One G] in
theorem layerReads_mappedDrop_iff {u v : List (Fin n)} {ns : ℕ → ℕ} {P : Fin n → Bool} {Q : ℕ → Bool}
    {e : Expr S u v} (ℓ : Expr.Labels G readers e) (hk : KindDrops Q P e) :
    LayerReads ns _ (Expr.labelsMap G readers f hin hout _ (readDropKLab P e ℓ)) ↔
    LayerReads ns _ (dropLab Q e ℓ) := by
  rw [layerReads_labelsMap]
  have he := dropReads_eq_readDropK Q P e hk
  have hl := dropLab_heq_readDropKLab Q P e ℓ hk
  exact ⟨layerReads_of_heq he.symm hl.symm, layerReads_of_heq he hl⟩

/-- Any decomposition of the mapped expression with unit labels and the prescribed retained readings
gives exactly the labels obtained by mapping and replacing readers. -/
theorem mappedDrop_heq_of_layerReads {u v u' v' : List (Fin n)} {ns : ℕ → ℕ} {P : Fin n → Bool}
    {Q : ℕ → Bool} {e : Expr S u v} {e' : Expr S' u' v'} {ℓ : Expr.Labels G readers e}
    {ℓ' : Expr.Labels G readers e'}
    (he : (⟨u,v,Expr.mapSig f hin hout (readDropK P e)⟩ : Σ a b, Expr S' a b) = ⟨u',v',e'⟩)
    (hk : KindDrops Q P e) (h : LabOne e ℓ) (h' : LabOne e' ℓ')
    (hr : LayerReads ns _ (dropLab Q e ℓ)) (hr' : LayerReads ns e' ℓ') :
    HEq (Expr.labelsMap G readers f hin hout _ (readDropKLab P e ℓ)) ℓ' :=
  labOne_heq_of_layerReads he (labOne_mappedDrop f hin hout P e ℓ h) h'
    ((layerReads_mappedDrop_iff f hin hout ℓ hk).mpr hr) hr'


end SymPlGH.Paper.Section14Record
