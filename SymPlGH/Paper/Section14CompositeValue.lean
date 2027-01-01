module

public import SymPlGH.Paper.Section14CompositeInsert
public import SymPlGH.Paper.Section14RecordPlusValueOps2

/-!
# The value of a composite (Section 14.10, Lemma 14.43)

A composite of maps (`Term`) whose maps are values on strings of letters (`NVal`) has the value of the
composite (`Term.val`): a composite is the composition of the values, a juxtaposition their tensor product,
an identity the identity of its string. Two composites that are equal by the identities of composites and
juxtapositions (`Term.Equiv`) are both typed or both not, have the same source and target, and, when typed,
the same entries at the indices of their strings (`Term.Equiv.sound`). The identities used are the
associativity of the composition (`NVal.comp_assoc_eqOn`), the interchange of a composite of tensor
products (`NVal.interchange_eqOn`) and the identity of the empty string as a unit of the tensor product.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open scoped BigOperators

variable {d : ℕ → ℕ}

/-! ## Identities of the values -/

theorem NVal.comp_assoc_eqOn (x y z : NVal) (hxy : x.tgt = y.src) (hyz : y.tgt = z.src) :
    NVal.EqOn d (NVal.comp d (NVal.comp d x y) z) (NVal.comp d x (NVal.comp d y z)) := by
  refine ⟨rfl, rfl, fun o i _ _ => ?_⟩
  have h1 : (NVal.comp d x y).tgt = z.src := hyz
  have h2 : x.tgt = (NVal.comp d y z).src := hxy
  rw [NVal.comp_f_plus d h1, NVal.comp_f_plus d h2]
  show sumOver d y.tgt (fun m => z.f o m * (NVal.comp d x y).f m i) =
    sumOver d x.tgt (fun k => (NVal.comp d y z).f o k * x.f k i)
  simp only [NVal.comp_f_plus d hxy, NVal.comp_f_plus d hyz]
  simp only [← sumOver_mul_left, ← sumOver_mul_right]
  rw [sumOver_comm]
  refine sumOver_congr d _ fun k _ => sumOver_congr d _ fun m _ => by ring

theorem NVal.interchange_eqOn (x y h k : NVal) (e1 : x.tgt = h.src) (e2 : y.tgt = k.src) :
    NVal.EqOn d (NVal.comp d (x.tensor y) (h.tensor k)) ((NVal.comp d x h).tensor (NVal.comp d y k)) := by
  refine ⟨rfl, rfl, fun o i _ _ => ?_⟩
  have e : (x.tensor y).tgt = (h.tensor k).src := by simp [NVal.tensor, e1, e2]
  rw [NVal.comp_f_plus d e, NVal.tensor_f]
  show _ = (NVal.comp d x h).f (o.take h.tgt.length) (i.take x.src.length) *
    (NVal.comp d y k).f (o.drop h.tgt.length) (i.drop x.src.length)
  rw [NVal.comp_f_plus d e1, NVal.comp_f_plus d e2]
  show sumOver d (x.tgt ++ y.tgt) _ = _
  rw [sumOver_app]
  rw [← sumOver_mul_right]
  refine sumOver_congr d _ fun a ha => ?_
  rw [← sumOver_mul_left]
  refine sumOver_congr d _ fun b hb => ?_
  have la : a.length = x.tgt.length := valid_length ha
  have la' : a.length = h.src.length := by rw [la, e1]
  rw [NVal.tensor_f, NVal.tensor_f]
  show h.f (o.take h.tgt.length) ((a ++ b).take h.src.length) * k.f (o.drop h.tgt.length) ((a ++ b).drop h.src.length) *
      (x.f ((a ++ b).take x.tgt.length) (i.take x.src.length) * y.f ((a ++ b).drop x.tgt.length) (i.drop x.src.length)) = _
  rw [List.take_left' la, List.drop_left' la, List.take_left' la', List.drop_left' la']
  ring

theorem NVal.tensor_assoc_eq (x y z : NVal) : (x.tensor y).tensor z = x.tensor (y.tensor z) := by
  obtain ⟨xs, xt, xf⟩ := x
  obtain ⟨ys, yt, yf⟩ := y
  obtain ⟨zs, zt, zf⟩ := z
  simp only [NVal.tensor, List.append_assoc, NVal.mk.injEq, true_and]
  funext o i
  simp only [List.length_append, List.take_take, List.drop_take, List.drop_drop,
    Nat.min_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, mul_assoc]

theorem NVal.unit_tensor_eqOn (x : NVal) : NVal.EqOn d ((NVal.idOn []).tensor x) x := by
  refine ⟨rfl, rfl, fun o i _ _ => ?_⟩
  rw [NVal.tensor_f]
  simp [NVal.idOn]

theorem NVal.tensor_unit_eqOn (x : NVal) : NVal.EqOn d (x.tensor (NVal.idOn [])) x := by
  refine ⟨by simp [NVal.tensor, NVal.idOn], by simp [NVal.tensor, NVal.idOn], fun o i ho hi => ?_⟩
  rw [NVal.tensor_f]
  have lo : o.length = x.tgt.length := valid_length (by simpa [NVal.tensor, NVal.idOn] using ho)
  have li : i.length = x.src.length := valid_length (by simpa [NVal.tensor, NVal.idOn] using hi)
  simp [NVal.idOn, List.take_of_length_le (le_of_eq lo), List.take_of_length_le (le_of_eq li),
    List.drop_of_length_le (le_of_eq lo), List.drop_of_length_le (le_of_eq li)]

/-! ## The value of a composite -/

variable {A : Type} (K : Kinds Letter A) (d) (vl : A → NVal)

/-- **The value of a composite**, from the values of its maps. -/
def Term.val : Term Letter A → NVal
  | .atom a => vl a
  | .ident w => NVal.idOn w
  | .comp f g => NVal.comp d (Term.val f) (Term.val g)
  | .tensor f g => (Term.val f).tensor (Term.val g)

/-- The values of the maps have the strings of their kinds. -/
structure KindsVal : Prop where
  src : ∀ a, (vl a).src = K.src a
  tgt : ∀ a, (vl a).tgt = K.tgt a

variable {K d vl}

theorem Term.val_src (hv : KindsVal K vl) : ∀ t : Term Letter A, (t.val d vl).src = t.src K
  | .atom a => hv.src a
  | .ident _ => rfl
  | .comp f _ => Term.val_src hv f
  | .tensor f g => by simp [Term.val, Term.src, NVal.tensor, Term.val_src hv f, Term.val_src hv g]

theorem Term.val_tgt (hv : KindsVal K vl) : ∀ t : Term Letter A, (t.val d vl).tgt = t.tgt K
  | .atom a => hv.tgt a
  | .ident _ => rfl
  | .comp _ g => Term.val_tgt hv g
  | .tensor f g => by simp [Term.val, Term.tgt, NVal.tensor, Term.val_tgt hv f, Term.val_tgt hv g]

/-- **The identities of composites and juxtapositions are sound for the values**: equal composites have the same
source and target, are both typed or both not, and, when typed, have values that agree at the indices of their
strings. -/
theorem Term.Equiv.sound (hv : KindsVal K vl) {t t' : Term Letter A} (h : Term.Equiv K t t') :
    t.src K = t'.src K ∧ t.tgt K = t'.tgt K ∧ (t.Typed K ↔ t'.Typed K) ∧
      (t.Typed K → NVal.EqOn d (t.val d vl) (t'.val d vl)) := by
  induction h with
  | refl t => exact ⟨rfl, rfl, Iff.rfl, fun _ => NVal.EqOn.refl _⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.1.symm, fun ht => (ih.2.2.2 (ih.2.2.1.mpr ht)).symm⟩
  | trans _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, ih1.2.1.trans ih2.2.1, ih1.2.2.1.trans ih2.2.2.1,
        fun ht => (ih1.2.2.2 ht).trans (ih2.2.2.2 (ih1.2.2.1.mp ht))⟩
  | @comp f f' g g' _ _ ihf ihg =>
      refine ⟨ihf.1, ihg.2.1, ?_, fun ht => ?_⟩
      · simp only [Term.Typed]
        rw [ihf.2.2.1, ihg.2.2.1, ihf.2.1, ihg.1]
      · obtain ⟨tf, tg, e⟩ := ht
        exact NVal.EqOn.comp (ihf.2.2.2 tf) (ihg.2.2.2 tg) (by rw [Term.val_tgt hv, Term.val_src hv, e])
  | tensor _ _ ihf ihg =>
      refine ⟨by simp [Term.src, ihf.1, ihg.1], by simp [Term.tgt, ihf.2.1, ihg.2.1], ?_, fun ht => ?_⟩
      · simp only [Term.Typed]; rw [ihf.2.2.1, ihg.2.2.1]
      · exact NVal.EqOn.tensor (ihf.2.2.2 ht.1) (ihg.2.2.2 ht.2)
  | comp_assoc f g h =>
      refine ⟨rfl, rfl, ?_, fun ht => ?_⟩
      · simp only [Term.Typed, Term.src, Term.tgt]; tauto
      · obtain ⟨⟨tf, tg, e1⟩, th, e2⟩ := ht
        exact NVal.comp_assoc_eqOn _ _ _ (by rw [Term.val_tgt hv, Term.val_src hv, e1])
          (by simp only [Term.tgt] at e2; rw [Term.val_tgt hv, Term.val_src hv, e2])
  | tensor_assoc f g h =>
      refine ⟨by simp [Term.src], by simp [Term.tgt], ?_, fun _ => ?_⟩
      · simp only [Term.Typed]; tauto
      · simp only [Term.val]; rw [NVal.tensor_assoc_eq]; exact NVal.EqOn.refl _
  | id_comp f =>
      refine ⟨rfl, rfl, ⟨fun ht => ht.2.1, fun ht => ⟨trivial, ht, rfl⟩⟩, fun _ => ?_⟩
      simp only [Term.val]
      rw [← Term.val_src hv f]
      exact comp_idOn_left _
  | comp_id f =>
      refine ⟨rfl, rfl, ⟨fun ht => ht.1, fun ht => ⟨ht, trivial, rfl⟩⟩, fun _ => ?_⟩
      simp only [Term.val]
      rw [← Term.val_tgt hv f]
      exact comp_idOn_right _
  | unit_tensor f =>
      exact ⟨by simp [Term.src], by simp [Term.tgt], ⟨fun ht => ht.2, fun ht => ⟨trivial, ht⟩⟩,
        fun _ => NVal.unit_tensor_eqOn _⟩
  | tensor_unit f =>
      exact ⟨by simp [Term.src], by simp [Term.tgt], ⟨fun ht => ht.1, fun ht => ⟨ht, trivial⟩⟩,
        fun _ => NVal.tensor_unit_eqOn _⟩
  | ident_append u v =>
      exact ⟨rfl, rfl, ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩, fun _ => (tensor_idOn_eqOn u v).symm⟩
  | interchange f g h k e1 e2 =>
      refine ⟨rfl, rfl, ?_, fun ht => ?_⟩
      · simp only [Term.Typed, Term.src, Term.tgt, e1, e2]; tauto
      · exact NVal.interchange_eqOn _ _ _ _ (by rw [Term.val_tgt hv, Term.val_src hv, e1])
          (by rw [Term.val_tgt hv, Term.val_src hv, e2])

end SymPlGH.Paper.Section14Composite
