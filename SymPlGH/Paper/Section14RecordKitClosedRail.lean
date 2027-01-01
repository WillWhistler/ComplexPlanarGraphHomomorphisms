module

public import SymPlGH.Paper.Section14RecordKitPlane
public import SymPlGH.Paper.WireSystemRealisableBoxes

/-!
# Realisable vectors on strings of wires and strands

At the wire system that finite type provides at the matrix of the datum (the replay table of the route), the
realisable vectors (`IsRealisable`) are taken here on strings whose letters are wires or the two strands
(`OnRail`). They are closed under juxtaposition (`real_juxt`), rotation (`real_rot`), closing a string against its
dual (`real_close`) and the exchange of the orientation of a strand letter, which carries the same physical data in both
orientations (`real_flipLast`, `real_flipFirst`). Gluing two vectors along a strand (`real_glue`) and the gadgets of
the closed trees follow: COPY of a strand on one leg (`real_unit`), the product of two vectors at a common strand colour
(`real_mul`), the strip of a strand on a string of wires with a vector at its inner leg (`real_strip`) and the listed
readouts (`real_dec`).

Lemma 14.13 (the boxes of the wire system), proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

variable (X) in
/-- A string of wires and strands: its letters have coordinates. -/
def OnRail (Y : Word) : Prop := ∀ a ∈ Y, a.1 ∈ railLetters X

theorem OnRail.append {Y₁ Y₂ : Word} (h₁ : OnRail X Y₁) (h₂ : OnRail X Y₂) : OnRail X (Y₁ ++ Y₂) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  exacts [h₁ a h, h₂ a h]

theorem OnRail.dual {Y : Word} (h : OnRail X Y) : OnRail X (WordNode.dualWord Y) := by
  intro a ha
  obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
  exact e ▸ h b hb

theorem onRail_old {Y : Word} (h : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) : OnRail X Y := mem_railLetters h

theorem onRail_strand (s b : Bool) : OnRail X [((𝕋).L.strand s, b)] := by
  intro a ha
  rw [List.mem_singleton.mp ha]
  exact (routeRailCoords X).strand s

theorem onRail_nil : OnRail X [] := fun _ h => absurd h List.not_mem_nil

/-- Validity reads only the letters, not their orientations. -/
theorem valid_of_fst {dim : ℕ → ℕ} : ∀ {W W' : Word} {l : List ℕ}, W.map Prod.fst = W'.map Prod.fst →
    Valid dim W l → Valid dim W' l
  | [], [], _, _, v => v
  | [], _ :: _, _, e, _ => by simp at e
  | _ :: _, [], _, e, _ => by simp at e
  | a :: W, a' :: W', l, e, v => by
      simp only [List.map_cons, List.cons.injEq] at e
      cases v with
      | cons h t => exact List.Forall₂.cons (e.1 ▸ h) (valid_of_fst e.2 t)

/-! ## Juxtaposition, rotation, closing -/

theorem real_juxt {Y₁ Y₂ : Word} (h₁ : OnRail X Y₁) (h₂ : OnRail X Y₂) {ψ₁ ψ₂ : List ℕ → (routeLetters X).K.K}
    (hψ₁ : IsRealisable X Y₁ ψ₁) (hψ₂ : IsRealisable X Y₂ ψ₂) :
    ∃ χ, IsRealisable X (Y₁ ++ Y₂) χ ∧ ∀ u v, Valid (𝕋).alphabet.dim Y₁ u → χ (u ++ v) = ψ₁ u * ψ₂ v := by
  refine ⟨fun l => ψ₁ (l.take Y₁.length) * ψ₂ (l.drop Y₁.length), ?_, fun u v vu => ?_⟩
  · rcases hψ₁ with r₁ | z₁
    · rcases hψ₂ with r₂ | z₂
      · exact Or.inl (RangeMap.parallel (routeRailCoords X).currentLength (by simp) h₁ (by simp) h₂ r₁ r₂)
      · exact Or.inr fun o i vo vi => by
          cases vi
          show ψ₁ _ * ψ₂ _ = 0
          rw [show ψ₂ _ = 0 from z₂ _ [] vo.drop_append List.Forall₂.nil, mul_zero]
    · exact Or.inr fun o i vo vi => by
        cases vi
        show ψ₁ _ * ψ₂ _ = 0
        rw [show ψ₁ _ = 0 from z₁ _ [] vo.take_append List.Forall₂.nil, zero_mul]
  · have lu : u.length = Y₁.length := valid_length vu
    simp only [← lu, List.take_left, List.drop_left]

theorem rangeMap_rotateRail (R : Word) : ∀ (W : Word), OnRail X W → OnRail X R → ∀ ψ : List ℕ → (routeLetters X).K.K,
    RangeMap D.residuePalette (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
      (tableRailEmbed (𝕋).L (routeLetters X).embed) (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
      (𝕋).alphabet.dim [] (W ++ R) (fun o _ => ψ o) →
    RangeMap D.residuePalette (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
      (tableRailEmbed (𝕋).L (routeLetters X).embed) (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
      (𝕋).alphabet.dim [] (R ++ W) (fun o _ => ψ (o.drop R.length ++ o.take R.length)) := by
  induction R using List.reverseRecOn with
  | nil =>
    intro W _ _ ψ h
    simpa using h
  | append_singleton R' x ih =>
    intro W hW hR ψ h
    have hR' : OnRail X R' := fun a ha => hR a (List.mem_append_left _ ha)
    have hx : x.1 ∈ railLetters X := hR x (List.mem_append_right _ (List.mem_singleton_self _))
    have hWR : OnRail X (W ++ R') := hW.append hR'
    have hxW : OnRail X (x :: W) := by
      intro a ha
      rcases List.mem_cons.mp ha with h' | h'
      · exact h' ▸ hx
      · exact hW a h'
    rw [← List.append_assoc] at h
    have r := RangeMap.rotate (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection (routeRailCoords X).iso hWR hx h
    have r' := ih (x :: W) hxW hR' (fun o => ψ (o.tail ++ [o.headD 0])) r
    rw [show R' ++ [x] ++ W = R' ++ x :: W by simp]
    refine r'.congr_valid fun o i vo _ => ?_
    obtain ⟨a, w, rfl, va, vw⟩ := valid_append_iff.mp vo
    cases vw with
    | cons hb vc =>
      rename_i b c
      have la : a.length = R'.length := valid_length va
      simp only [List.drop_left' la, List.take_left' la, List.cons_append, List.tail_cons, List.headD_cons,
        List.length_append, List.length_singleton]
      rw [show R'.length + 1 = (a ++ [b]).length by simp [la],
        show a ++ b :: c = (a ++ [b]) ++ c by simp, List.drop_left, List.take_left]
      simp

theorem real_rot {W R : Word} (hW : OnRail X W) (hR : OnRail X R) {ψ : List ℕ → (routeLetters X).K.K}
    (h : IsRealisable X (W ++ R) ψ) :
    ∃ χ, IsRealisable X (R ++ W) χ ∧ ∀ r w, Valid (𝕋).alphabet.dim R r → χ (r ++ w) = ψ (w ++ r) := by
  refine ⟨fun l => ψ (l.drop R.length ++ l.take R.length), ?_, fun r w vr => ?_⟩
  · rcases h with h | h
    · exact Or.inl (rangeMap_rotateRail R W hW hR ψ h)
    · exact Or.inr fun o i vo vi => h _ i (List.rel_append vo.drop_append vo.take_append) vi
  · have lr : r.length = R.length := valid_length vr
    simp only [← lr, List.take_left, List.drop_left]

theorem real_close {Y₁ Y Y₂ : Word} (h₁ : OnRail X Y₁) (hY : OnRail X Y) (h₂ : OnRail X Y₂)
    {ψ : List ℕ → (routeLetters X).K.K} (h : IsRealisable X (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) ψ) :
    IsRealisable X (Y₁ ++ Y₂)
      fun l => sumOver (𝕋).alphabet.dim Y (fun x => ψ (l.take Y₁.length ++ ((x ++ x.reverse) ++ l.drop Y₁.length))) := by
  rcases h with h | h
  · set P := WordNode.dualWord Y with hP
    have hdP : WordNode.dualWord P = Y := dualWord_dualWord Y
    have oldP : OnRail X P := hY.dual
    have oldDP : OnRail X (WordNode.dualWord P ++ P) := oldP.dual.append oldP
    have oldMid : OnRail X (Y₁ ++ ((WordNode.dualWord P ++ P) ++ Y₂)) := h₁.append (oldDP.append h₂)
    have cap := RangeMap.cap (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection P oldP
    have id₁ := RangeMap.projector (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection Y₁ h₁
    have id₂ := RangeMap.projector (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection Y₂ h₂
    have g := RangeMap.parallel (routeRailCoords X).currentLength h₁ h₁ (oldDP.append h₂)
      (fun a ha => by simpa using h₂ a (by simpa using ha)) id₁
      (RangeMap.parallel (routeRailCoords X).currentLength oldDP (by simp) h₂ h₂ cap id₂)
    have h' : RangeMap D.residuePalette (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
        (tableRailEmbed (𝕋).L (routeLetters X).embed)
        (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
        (𝕋).alphabet.dim [] (Y₁ ++ ((WordNode.dualWord P ++ P) ++ Y₂)) (fun o _ => ψ o) := by
      rw [hdP]; exact h
    have c := RangeMap.series (routeRailCoords X).iso oldMid h' g
    simp only [List.nil_append] at c
    refine Or.inl (c.congr_valid fun o i vo _ => ?_)
    have e := capAt_layer (A := ⟨(𝕋).alphabet.dim, fun _ _ _ _ _ => 0⟩) (L := Y₁) (P := P) (R := Y₂)
      (fun m => ψ m) o vo
    simp only [List.length_nil, List.take_zero, List.drop_zero, true_and] at e ⊢
    rw [e, hdP]
  · refine Or.inr fun o i vo vi => ?_
    show sumOver _ Y _ = 0
    rw [sumOver_congr _ Y fun x vx => h _ [] (valid_close vo vx) List.Forall₂.nil]
    exact sumOver_zeros _ Y

/-! ## The orientation of a strand letter -/

theorem strand_same (s b : Bool) :
    SamePhysical D.residuePalette (tableRailFine (𝕋).L (routeLetters X).fine)
      (tableRailEmbed (𝕋).L (routeLetters X).embed) (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
      ((𝕋).L.strand s, b) ((𝕋).L.strand s, !b) := by
  have flip := strand_samePhysical (fine := (routeLetters X).fine) (embed := (routeLetters X).embed)
    (current := (routeLetters X).current) (routeRailCoords X).strandsApart s
  cases b
  · exact ⟨flip.1.symm, flip.2.1.symm, flip.2.2.1.symm, fun j c => (flip.2.2.2 j c).symm⟩
  · exact flip

theorem forall₂_same_refl (W : Word) :
    List.Forall₂ (SamePhysical D.residuePalette (tableRailFine (𝕋).L (routeLetters X).fine)
      (tableRailEmbed (𝕋).L (routeLetters X).embed) (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current))
      W W :=
  List.forall₂_same.mpr fun a _ => SamePhysical.refl a

theorem real_flipLast (s b : Bool) {U : Word} {ψ : List ℕ → (routeLetters X).K.K}
    (h : IsRealisable X (U ++ [((𝕋).L.strand s, b)]) ψ) : IsRealisable X (U ++ [((𝕋).L.strand s, !b)]) ψ := by
  rcases h with h | h
  · exact Or.inl (RangeMap.congr_same List.Forall₂.nil
      (List.rel_append (forall₂_same_refl U) (List.Forall₂.cons (strand_same s b) List.Forall₂.nil)) h)
  · exact Or.inr fun o i vo vi => h o i (valid_of_fst (by simp) vo) vi

theorem real_flipFirst (s b : Bool) {U : Word} {ψ : List ℕ → (routeLetters X).K.K}
    (h : IsRealisable X ([((𝕋).L.strand s, b)] ++ U) ψ) : IsRealisable X ([((𝕋).L.strand s, !b)] ++ U) ψ := by
  rcases h with h | h
  · exact Or.inl (RangeMap.congr_same List.Forall₂.nil
      (List.rel_append (List.Forall₂.cons (strand_same s b) List.Forall₂.nil) (forall₂_same_refl U)) h)
  · exact Or.inr fun o i vo vi => h o i (valid_of_fst (by simp) vo) vi

theorem real_cast {Y Y' : Word} {ψ : List ℕ → (routeLetters X).K.K} (h : IsRealisable X Y ψ) (e : Y = Y') :
    IsRealisable X Y' ψ := e ▸ h

/-! ## Gluing along a strand -/

theorem sum_strand_fin {M : Type} [AddCommMonoid M] (s : Bool) (f : ℕ → M) :
    ∑ a : Fin ((𝕋).alphabet.dim ((𝕋).L.strand s)), f a.val = ∑ x : Fin (𝕋).q, f x.val := by
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range f, (𝕋).dim_strand s]

/-- **Two vectors glued along a strand**: a vector on `U A_s` and a vector on `A_s^∨ V`, their strand legs
joined and summed. -/
theorem real_glue (s : Bool) {U V : Word} (hU : OnRail X U) (hV : OnRail X V) {ψ φ : List ℕ → (routeLetters X).K.K}
    (hψ : IsRealisable X (U ++ [((𝕋).L.strand s, false)]) ψ) (hφ : IsRealisable X ([((𝕋).L.strand s, true)] ++ V) φ) :
    ∃ χ, IsRealisable X (U ++ V) χ ∧ ∀ u v, Valid (𝕋).alphabet.dim U u →
      χ (u ++ v) = ∑ x : Fin (𝕋).q, ψ (u ++ [x.val]) * φ (x.val :: v) := by
  obtain ⟨χ₀, r₀, e₀⟩ := real_juxt (hU.append (onRail_strand s false)) ((onRail_strand s true).append hV) hψ hφ
  have ew : U ++ [((𝕋).L.strand s, false)] ++ ([((𝕋).L.strand s, true)] ++ V) =
      U ++ (([((𝕋).L.strand s, false)] ++ WordNode.dualWord [((𝕋).L.strand s, false)]) ++ V) := by
    simp [WordNode.dualWord]
  have cl := real_close hU (onRail_strand s false) hV (real_cast r₀ ew)
  refine ⟨_, cl, fun u v vu => ?_⟩
  have lu : u.length = U.length := valid_length vu
  simp only [← lu, List.take_left, List.drop_left]
  show ∑ a : Fin ((𝕋).alphabet.dim ((𝕋).L.strand s)), χ₀ (u ++ (([a.val] ++ [a.val].reverse) ++ v)) = _
  rw [← sum_strand_fin s (fun x => ψ (u ++ [x]) * φ (x :: v))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have va : Valid (𝕋).alphabet.dim (U ++ [((𝕋).L.strand s, false)]) (u ++ [a.val]) :=
    List.rel_append vu (List.Forall₂.cons a.isLt List.Forall₂.nil)
  rw [show u ++ (([a.val] ++ [a.val].reverse) ++ v) = (u ++ [a.val]) ++ (a.val :: v) by simp, e₀ _ _ va]

/-! ## The gadgets -/

theorem allEqual_three {x b p : ℕ} : AllEqual [x, b, p] ↔ x = b ∧ b = p := by
  constructor
  · intro h
    exact ⟨h x (by simp) b (by simp), h b (by simp) p (by simp)⟩
  · rintro ⟨rfl, rfl⟩
    intro a ha c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha hc
    rw [ha, hc]

theorem real_copy (s : Bool) (n : ℕ) :
    IsRealisable X (List.replicate n ((𝕋).L.strand s, true)) (fun o => if AllEqual o then 1 else 0) :=
  Or.inl (((routeTableInputs X).replayTable_copyRange (route_fd X) (routeTyping X) s n).congr_valid
    fun o i _ _ => by rw [ReplayTable.alphabet_coupon_copy])

/-- **COPY of a strand on one leg**: the vector `1` on `A_s`. -/
theorem real_unit (s : Bool) :
    ∃ χ, IsRealisable X [((𝕋).L.strand s, false)] χ ∧ ∀ p, χ [p] = 1 := by
  have h := real_flipLast s true (U := []) (real_copy (X := X) s 1)
  refine ⟨_, h, fun p => ?_⟩
  have : AllEqual [p] := fun a ha b hb => by
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]
  simp [this]

/-- **The product of two vectors at a common strand colour**, through COPY of the strand on three legs. -/
theorem real_mul (s : Bool) {U V : Word} (hU : OnRail X U) (hV : OnRail X V) {ψ φ : List ℕ → (routeLetters X).K.K}
    (hψ : IsRealisable X (U ++ [((𝕋).L.strand s, false)]) ψ) (hφ : IsRealisable X (V ++ [((𝕋).L.strand s, false)]) φ) :
    ∃ χ, IsRealisable X (U ++ V ++ [((𝕋).L.strand s, false)]) χ ∧ ∀ u v p, Valid (𝕋).alphabet.dim U u →
      Valid (𝕋).alphabet.dim V v → p < (𝕋).q → χ (u ++ v ++ [p]) = ψ (u ++ [p]) * φ (v ++ [p]) := by
  have rt : OnRail X [((𝕋).L.strand s, true)] := onRail_strand s true
  have rf : OnRail X [((𝕋).L.strand s, false)] := onRail_strand s false
  have Q := real_cast (real_copy (X := X) s 3) (show List.replicate 3 ((𝕋).L.strand s, true) = [((𝕋).L.strand s, true)] ++ [((𝕋).L.strand s, true), ((𝕋).L.strand s, true)] from rfl)
  obtain ⟨χ₁, r₁, e₁⟩ := real_glue s hU (rt.append rt) hψ Q
  obtain ⟨χ₂, r₂, e₂⟩ := real_rot (W := U ++ [((𝕋).L.strand s, true)]) (R := [((𝕋).L.strand s, true)]) (hU.append rt) rt
    (real_cast r₁ (show U ++ [((𝕋).L.strand s, true), ((𝕋).L.strand s, true)] = U ++ [((𝕋).L.strand s, true)] ++ [((𝕋).L.strand s, true)] by simp))
  have r₂' := real_flipLast s true (U := [((𝕋).L.strand s, true)] ++ U) (real_cast r₂ (by simp))
  have hφt := real_flipLast s false hφ
  obtain ⟨φ₂, rφ, eφ⟩ := real_rot (W := V) (R := [((𝕋).L.strand s, true)]) hV rt hφt
  obtain ⟨χ₃, r₃, e₃⟩ := real_glue s (rt.append hU) hV r₂' rφ
  obtain ⟨χ₄, r₄, e₄⟩ := real_rot (W := [((𝕋).L.strand s, true)]) (R := U ++ V) rt (hU.append hV)
    (real_cast r₃ (show [((𝕋).L.strand s, true)] ++ U ++ V = [((𝕋).L.strand s, true)] ++ (U ++ V) by simp))
  refine ⟨χ₄, real_flipLast s true r₄, fun u v p vu vv hp => ?_⟩
  have vuv : Valid (𝕋).alphabet.dim (U ++ V) (u ++ v) := List.rel_append vu vv
  have vp : Valid (𝕋).alphabet.dim [((𝕋).L.strand s, true)] [p] :=
    List.Forall₂.cons (by rw [(𝕋).dim_strand s]; exact hp) List.Forall₂.nil
  rw [e₄ _ _ vuv, show [p] ++ (u ++ v) = ([p] ++ u) ++ v by simp, e₃ _ _ (List.rel_append vp vu)]
  have step : ∀ b : Fin (𝕋).q, χ₂ ([p] ++ u ++ [b.val]) * φ₂ (b.val :: v) =
      (∑ x : Fin (𝕋).q, ψ (u ++ [x.val]) * (if AllEqual [x.val, b.val, p] then 1 else 0)) * φ (v ++ [b.val]) := by
    intro b
    have vb : Valid (𝕋).alphabet.dim [((𝕋).L.strand s, true)] [b.val] :=
      List.Forall₂.cons (by rw [(𝕋).dim_strand s]; exact b.isLt) List.Forall₂.nil
    rw [show [p] ++ u ++ [b.val] = [p] ++ (u ++ [b.val]) by simp, e₂ _ _ vp,
      show u ++ [b.val] ++ [p] = u ++ [b.val, p] by simp, e₁ _ _ vu,
      show b.val :: v = [b.val] ++ v from rfl, eφ _ _ vb]
  rw [Finset.sum_congr rfl fun b _ => step b]
  have inner : ∀ b : Fin (𝕋).q, (∑ x : Fin (𝕋).q, ψ (u ++ [x.val]) *
      (if AllEqual [x.val, b.val, p] then (1 : (routeLetters X).K.K) else 0)) =
      if b.val = p then ψ (u ++ [b.val]) else 0 := by
    intro b
    rw [Finset.sum_eq_single b]
    · by_cases hb : b.val = p
      · rw [if_pos (allEqual_three.2 ⟨rfl, hb⟩), if_pos hb, mul_one]
      · rw [if_neg (fun h => hb (allEqual_three.1 h).2), if_neg hb, mul_zero]
    · intro x _ hx
      rw [if_neg (fun h => hx (Fin.ext (allEqual_three.1 h).1)), mul_zero]
    · simp
  simp only [inner]
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h)), zero_mul]
  · simp

/-- **The strip of a strand on a string of wires `Y`, with a vector at its inner leg**: on `Y^∨ Z Y A_s`, at the
indices `y'` on `Y^∨`, `z` on `Z`, `y` on `Y` and the colour `p`, the sum over the colours `i` of the block
`h^Y_{p i}(y, y'^r)` of the passage times the vector on `Z A_s` at `z i`. -/
theorem real_strip (s : Bool) (Y : Word) {Z : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) (hZ : OnRail X Z)
    {ψ : List ℕ → (routeLetters X).K.K} (hψ : IsRealisable X (Z ++ [((𝕋).L.strand s, false)]) ψ) :
    ∃ χ, IsRealisable X (WordNode.dualWord Y ++ Z ++ Y ++ [((𝕋).L.strand s, false)]) χ ∧
      ∀ y' z y p, Valid (𝕋).alphabet.dim (WordNode.dualWord Y) y' → Valid (𝕋).alphabet.dim Z z →
        Valid (𝕋).alphabet.dim Y y → p < (𝕋).q →
        χ (y' ++ z ++ y ++ [p]) = ∑ i : Fin (𝕋).q, wordBlock (𝕋).q ((𝕋).pass s) Y p i.val y y'.reverse *
          ψ (z ++ [i.val]) := by
  have rY : OnRail X Y := onRail_old hY
  have rt : OnRail X [((𝕋).L.strand s, true)] := onRail_strand s true
  have S : IsRealisable X (stripWordOf (𝕋) s Y) (fun o => ReplayTable.stripEntry (𝕋).q ((𝕋).pass s)
      (stripWordOf (𝕋) s Y) o) :=
    Or.inl ((stripRange (routeRailCoords X) s Y fun a ha => ⟨mem_railLetters hY a ha, hY a ha⟩).congr_valid
      fun o i _ _ => by rw [ReplayTable.alphabet_coupon_strip])
  have S' := real_flipFirst s false (U := Y ++ ([((𝕋).L.strand s, true)] ++ WordNode.dualWord Y)) S
  obtain ⟨χ₁, r₁, e₁⟩ := real_glue s hZ (rY.append (rt.append rY.dual)) hψ S'
  obtain ⟨χ₂, r₂, e₂⟩ := real_rot (W := Z ++ Y ++ [((𝕋).L.strand s, true)]) (R := WordNode.dualWord Y) ((hZ.append rY).append rt) rY.dual
    (real_cast r₁ (by simp))
  refine ⟨χ₂, real_cast (real_flipLast s true (U := WordNode.dualWord Y ++ Z ++ Y) (real_cast r₂ (by simp)))
    (by simp), fun y' z y p vy' vz vy hp => ?_⟩
  rw [show y' ++ z ++ y ++ [p] = y' ++ (z ++ y ++ [p]) by simp, e₂ _ _ vy',
    show z ++ y ++ [p] ++ y' = z ++ (y ++ ([p] ++ y')) by simp, e₁ _ _ vz]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ly : y.length = Y.length := valid_length vy
  have ly' : y'.reverse.length = Y.length := by
    rw [List.length_reverse, valid_length vy', length_dualWord]
  have e := stripEntry_eq' (𝕋).q ((𝕋).pass s) ((𝕋).L.strand s, false) ((𝕋).L.strand s, true) Y i.val p y y'.reverse ly ly'
  rw [List.reverse_reverse] at e
  rw [mul_comm]
  congr 1

/-- **A listed readout of the table** on the string `Z` of wires is realisable on `Z A_s`. -/
theorem real_dec (s : Bool) {l : ℕ} (hl : l ∈ (𝕋).decoders s) (Z : Word) (hZ : ∀ a ∈ Z, a.1 ∈ (𝕋).oldLetters) :
    IsRealisable X (Z ++ [((𝕋).L.strand s, false)])
      (fun o => (𝕋).old.coupon l [] (Z ++ [((𝕋).L.strand s, false)]) o []) := by
  rcases (routeTableInputs X).replayTable_decoderRange (route_fd X) (routeTyping X)
      (routeInputs_spec X (routeTyping X)).1 s l hl Z hZ with h | h
  · refine Or.inl (h.congr_valid fun o i _ vi => ?_)
    cases vi
    rw [(𝕋).alphabet_coupon_decoder hl]
  · exact Or.inr fun o _ _ _ => h o

end Route

end SymPlGH.Paper.Section14RecordKit
