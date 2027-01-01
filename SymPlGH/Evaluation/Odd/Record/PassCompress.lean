module

public import SymPlGH.Evaluation.Odd.Record.PassNaturalProj
public import SymPlGH.Evaluation.Odd.Record.LetterNaturalCable

/-!
# Passages compressed to the ranges of the pieces

Lemma 15.17 (the projection rule; the passage of a lift through a physical word),
Lemma 15.17 (the half-passages of the bundles, natural for the structural arrows, their
products and units), Lemma 15.24.

For passages `π a b : H_a b → b H_a` of the letter algebras and projections `Q_a` of the letter algebras, the compressed
passages are `π_Q a b = π a b (Q_a ⊗ 1_b)` (`compressPass`): the restriction of `π` to the ranges of `Q`.

* `passStep_comp_in`, `passStep_comp_out`: maps before and after a cabling step `(p ⊗ 1)(1 ⊗ q)` pass through it,
  `(p (Q ⊗ 1)) ⋆ (q (P ⊗ 1)) = (p ⋆ q)(Q ⊗ P ⊗ 1)` and `((1 ⊗ Q) p) ⋆ ((1 ⊗ P) q) = ((1 ⊗ Q) ⊗ P)(p ⋆ q)`;
* `passWord_compressPass`: the passage of a word for the compressed passages is the passage of the word restricted to
  the range of the projection of the word, `π_{Q,U} = π_U (⊗Q_U ⊗ 1_b)`;
* `passNatural_projWord_of`: if every `π a b` passes the range of `Q_a`, `π a b (Q_a ⊗ 1) = (1 ⊗ Q_a) π a b`, the
  projection `⊗Q_U` of every word passes the physical letters;
* `passNatural_compressPass`: a map compressed by `⊗Q` that passes the physical letters by `π` passes them by the
  compressed passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### Maps before and after a cabling step -/

/-- **Maps before the cabling step**: `(p (Q ⊗ 1_b)) ⋆ (q (P ⊗ 1_b)) = (p ⋆ q)(Q ⊗ P ⊗ 1_b)`. -/
theorem passStep_comp_in {H J : List (Fin R.letters)} {b : Fin R.letters} (p : R.OMap (H ++ [b]) ([b] ++ H))
    (q : R.OMap (J ++ [b]) ([b] ++ J)) (Q : R.OMap H H) (P : R.OMap J J)
    (hq : R.OBimod laws q) (hQ : R.OBimod laws Q) (hP : R.OBimod laws P) :
    passStep laws (ocomp laws p (otensor laws Q (oid laws [b])))
        (ocomp laws q (otensor laws P (oid laws [b]))) =
      ocomp laws (passStep laws p q) (otensor laws Q (otensor laws P (oid laws [b]))) := by
  have hq' : R.OBimod laws (ocomp laws q (otensor laws P (oid laws [b]))) :=
    obimod_ocomp hq (obimod_otensor hP (obimod_oid laws _))
  have hQb : R.OBimod laws (otensor laws Q (oid laws [b])) := obimod_otensor hQ (obimod_oid laws _)
  -- both `(1_H ⊗ q)(Q ⊗ P ⊗ 1_b)` and `((Q ⊗ 1_b) ⊗ 1_J)(1_H ⊗ q (P ⊗ 1_b))` are `Q ⊗ q (P ⊗ 1_b)`
  have eL : ocomp laws (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q))
      (otensor laws Q (otensor laws P (oid laws [b]))) =
      ocast R rfl (List.append_assoc H [b] J).symm
        (otensor laws Q (ocomp laws q (otensor laws P (oid laws [b])))) := by
    rw [← ocast_rfl (otensor laws Q (otensor laws P (oid laws [b]))), ← ocast_ocomp laws rfl rfl _,
      otensor_ocomp_obimod laws _ _ _ _ hQ hq, ocomp_oid_left laws Q hQ.1]
  have eR : ocomp laws (otensor laws (otensor laws Q (oid laws [b])) (oid laws J))
      (ocast R rfl (List.append_assoc H [b] J).symm
        (otensor laws (oid laws H) (ocomp laws q (otensor laws P (oid laws [b]))))) =
      ocast R rfl (List.append_assoc H [b] J).symm
        (otensor laws Q (ocomp laws q (otensor laws P (oid laws [b])))) := by
    rw [otensor_assoc, otensor_oid_oid, ← ocast_ocomp laws rfl _ _,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hq'.1]
  unfold passStep
  rw [← ocomp_assoc, eL, ← eR, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hQb (obimod_oid laws J),
    ocomp_oid_right]

/-- **Maps after the cabling step**: `((1_b ⊗ Q) p) ⋆ ((1_b ⊗ P) q) = ((1_b ⊗ Q) ⊗ P)(p ⋆ q)`. -/
theorem passStep_comp_out {H J : List (Fin R.letters)} {b : Fin R.letters} (p : R.OMap (H ++ [b]) ([b] ++ H))
    (q : R.OMap (J ++ [b]) ([b] ++ J)) (Q : R.OMap H H) (P : R.OMap J J)
    (hp : R.OBimod laws p) (hP : R.OBimod laws P) :
    passStep laws (ocomp laws (otensor laws (oid laws [b]) Q) p)
        (ocomp laws (otensor laws (oid laws [b]) P) q) =
      ocomp laws (otensor laws (otensor laws (oid laws [b]) Q) P) (passStep laws p q) := by
  have h1P : R.OBimod laws (otensor laws (oid laws [b]) P) := obimod_otensor (obimod_oid laws _) hP
  have s3 : ocomp laws (otensor laws (oid laws (H ++ [b])) P)
      (ocast R rfl (List.append_assoc H [b] J).symm (otensor laws (oid laws H) q)) =
      ocast R rfl (List.append_assoc H [b] J).symm
        (otensor laws (oid laws H) (ocomp laws (otensor laws (oid laws [b]) P) q)) := by
    rw [oid_append_otensor, ← ocast_ocomp laws rfl _ _,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws H) h1P, ocomp_oid_right]
  unfold passStep
  rw [← s3]
  simp only [ocomp_assoc]
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws J), ocomp_oid_right,
    ocomp_oid_left laws P hP.1, otensor_ocomp_obimod laws _ _ _ _ hp hP, ocomp_oid_right]

variable {p : ℕ} {base : Fin p → Fin R.letters}

variable (laws) in
/-- **The passages compressed to the ranges of projections of the letter algebras**:
`π_Q a b = π a b (Q_a ⊗ 1_b)`. -/
def compressPass (pass : R.Passages base) (Q : R.LetterProjections base) : R.Passages base :=
  fun a b => ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b]))

/-- The passage compressed to the ranges of the pieces is a bimodule map. -/
theorem obimod_compressPass {pass : R.Passages base} {Q : R.LetterProjections base}
    (hpb : ∀ a b, R.OBimod laws (pass a b)) (hQb : ∀ a, R.OBimod laws (Q a)) (a : Fin p) (b : Fin R.letters) :
    R.OBimod laws (compressPass laws pass Q a b) :=
  obimod_ocomp (hpb a b) (obimod_otensor (hQb a) (obimod_oid laws _))

/-- **The passage of a word for the compressed passages** is the passage of the word on the range of its projection:
`π_{Q,U} = π_U (⊗Q_U ⊗ 1_b)`. -/
theorem passWord_compressPass (pass : R.Passages base) (Q : R.LetterProjections base)
    (hpb : ∀ a b, R.OBimod laws (pass a b)) (hQb : ∀ a, R.OBimod laws (Q a)) (b : Fin R.letters) :
    ∀ U : List (Fin p), passWord laws (compressPass laws pass Q) b U =
      ocomp laws (passWord laws pass b U) (otensor laws (projWord laws Q U) (oid laws [b]))
  | [] => by
    change oid laws [b] = ocomp laws (oid laws [b]) (otensor laws (oid laws []) (oid laws [b]))
    rw [otensor_oid_oid]
    exact (ocomp_oid_right laws _).symm
  | a :: U => by
    have hq := obimod_passWord laws pass hpb b U
    have hPU := obimod_projWord laws Q hQb U
    have key := passStep_comp_in (pass a b) (passWord laws pass b U) (Q a) (projWord laws Q U) hq (hQb a) hPU
    rw [← passWord_compressPass pass Q hpb hQb b U] at key
    have hS : HEq (passWord laws (compressPass laws pass Q) b (a :: U))
        (passStep laws (compressPass laws pass Q a b) (passWord laws (compressPass laws pass Q) b U)) :=
      heq_passWord_cons _ b a U
    have hS' : HEq (passWord laws pass b (a :: U)) (passStep laws (pass a b) (passWord laws pass b U)) :=
      heq_passWord_cons pass b a U
    have hX : HEq (otensor laws (projWord laws Q (a :: U)) (oid laws [b]))
        (otensor laws (Q a) (otensor laws (projWord laws Q U) (oid laws [b]))) := by
      refine (heq_otensor (by simp [jflat_cons]) (by simp [jflat_cons]) rfl rfl (heq_ocast _ _ _)
        HEq.rfl).trans ?_
      rw [otensor_assoc]
      exact heq_ocast _ _ _
    apply eq_of_heq
    refine hS.trans ((heq_of_eq key).trans ?_)
    exact heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hS'.symm hX.symm

/-- **The projection of a word passes the physical letters** when the passage of every letter algebra passes the
range of its projection: from `π a b (Q_a ⊗ 1) = (1 ⊗ Q_a) π a b` by cabling. -/
theorem passWord_projWord_natural (pass : R.Passages base) (Q : R.LetterProjections base)
    (hpb : ∀ a b, R.OBimod laws (pass a b)) (hQb : ∀ a, R.OBimod laws (Q a))
    (hnat : ∀ a b, ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (Q a)) (pass a b)) (b : Fin R.letters) :
    ∀ U : List (Fin p), ocomp laws (passWord laws pass b U) (otensor laws (projWord laws Q U) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (projWord laws Q U)) (passWord laws pass b U)
  | [] => by
    change ocomp laws (oid laws [b]) (otensor laws (oid laws []) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (oid laws [])) (oid laws [b])
    rw [otensor_oid_oid, otensor_oid_oid]
    exact (ocomp_oid_right laws (oid laws [b])).trans (ocomp_oid_right laws (oid laws [b])).symm
  | a :: U => by
    have hq := obimod_passWord laws pass hpb b U
    have hPU := obimod_projWord laws Q hQb U
    have k1 := passStep_comp_in (pass a b) (passWord laws pass b U) (Q a) (projWord laws Q U) hq (hQb a) hPU
    have k2 := passStep_comp_out (pass a b) (passWord laws pass b U) (Q a) (projWord laws Q U) (hpb a b) hPU
    rw [hnat a b, passWord_projWord_natural pass Q hpb hQb hnat b U, k2] at k1
    have hS : HEq (passWord laws pass b (a :: U)) (passStep laws (pass a b) (passWord laws pass b U)) :=
      heq_passWord_cons pass b a U
    have hX : HEq (otensor laws (projWord laws Q (a :: U)) (oid laws [b]))
        (otensor laws (Q a) (otensor laws (projWord laws Q U) (oid laws [b]))) := by
      refine (heq_otensor (by simp [jflat_cons]) (by simp [jflat_cons]) rfl rfl (heq_ocast _ _ _)
        HEq.rfl).trans ?_
      rw [otensor_assoc]
      exact heq_ocast _ _ _
    have hY : HEq (otensor laws (oid laws [b]) (projWord laws Q (a :: U)))
        (otensor laws (otensor laws (oid laws [b]) (Q a)) (projWord laws Q U)) := by
      refine (heq_otensor rfl rfl (by simp [jflat_cons]) (by simp [jflat_cons]) HEq.rfl
        (heq_ocast _ _ _)).trans ?_
      rw [otensor_assoc]
      exact (heq_ocast _ _ _).symm
    apply eq_of_heq
    refine (heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hS hX).trans ?_
    refine (heq_of_eq k1.symm).trans ?_
    exact heq_ocomp (by simp [jflat_cons]) (by simp [jflat_cons]) (by simp [jflat_cons]) hY.symm hS.symm

/-- **The projection of a word passes the physical letters** (Section 15), from the letters. -/
theorem passNatural_projWord_of (pass : R.Passages base) (Q : R.LetterProjections base)
    (hpb : ∀ a b, R.OBimod laws (pass a b)) (hQb : ∀ a, R.OBimod laws (Q a))
    (hnat : ∀ a b, ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (Q a)) (pass a b)) (U : List (Fin p)) :
    R.PassNatural laws pass (projWord laws Q U) :=
  fun b => passWord_projWord_natural pass Q hpb hQb hnat b U

/-- **A compressed map passing the physical letters passes them by the compressed passages.** -/
theorem passNatural_compressPass (pass : R.Passages base) (Q : R.LetterProjections base)
    (hpb : ∀ a b, R.OBimod laws (pass a b)) (hQb : ∀ a, R.OBimod laws (Q a))
    (hnat : ∀ a b, ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (Q a)) (pass a b))
    {U V : List (Fin p)} {f : R.OMap (R.jflat base U) (R.jflat base V)} (hf : R.OBimod laws f)
    (hfU : ocomp laws f (projWord laws Q U) = f) (hfV : ocomp laws (projWord laws Q V) f = f)
    (hn : R.PassNatural laws pass f) : R.PassNatural laws (compressPass laws pass Q) f := by
  intro b
  have hP := passWord_projWord_natural pass Q hpb hQb hnat b U
  rw [passWord_compressPass pass Q hpb hQb b V, passWord_compressPass pass Q hpb hQb b U, ← ocomp_assoc,
    ← otensor_ocomp_oid _ _ hf, hfV, hn b, hP, ocomp_assoc, ← oid_otensor_ocomp _ _ hf, hfU]

/-! ### Projections of words for two families -/

/-- The projection of a word for the letterwise composite of two families of projections. -/
theorem projWord_ocomp (Q P : R.LetterProjections base) (hQ : ∀ a, R.OBimod laws (Q a))
    (hP : ∀ a, R.OBimod laws (P a)) :
    ∀ U : List (Fin p), ocomp laws (projWord laws Q U) (projWord laws P U) =
      projWord laws (fun a => ocomp laws (Q a) (P a)) U
  | [] => ocomp_oid_right laws _
  | a :: U => by
    change ocomp laws (ocast R _ _ (otensor laws (Q a) (projWord laws Q U)))
      (ocast R _ _ (otensor laws (P a) (projWord laws P U))) = ocast R _ _ _
    rw [← ocast_ocomp, otensor_ocomp laws _ _ _ _ (hP a).2.2 (obimod_projWord laws Q hQ U).2.1,
      projWord_ocomp Q P hQ hP U]

/-- **Compressing by a smaller family**: for `Q_a ≤ P_a`, `Q f Q = Q (P f P) Q`. -/
theorem compress_sub (P Q : R.LetterProjections base) (hPb : ∀ a, R.OBimod laws (P a))
    (hQb : ∀ a, R.OBimod laws (Q a)) (hQP : ∀ a, ocomp laws (P a) (Q a) = Q a)
    (hQP' : ∀ a, ocomp laws (Q a) (P a) = Q a) {U V : List (Fin p)}
    (f : R.OMap (R.jflat base U) (R.jflat base V)) :
    compress laws Q f = ocomp laws (projWord laws Q V) (ocomp laws (compress laws P f) (projWord laws Q U)) := by
  have e1 : ocomp laws (projWord laws Q V) (projWord laws P V) = projWord laws Q V := by
    rw [projWord_ocomp Q P hQb hPb V, show (fun a => ocomp laws (Q a) (P a)) = Q from funext hQP']
  have e2 : ocomp laws (projWord laws P U) (projWord laws Q U) = projWord laws Q U := by
    rw [projWord_ocomp P Q hPb hQb U, show (fun a => ocomp laws (P a) (Q a)) = Q from funext hQP]
  unfold compress
  simp only [ocomp_assoc]
  rw [e1, ← ocomp_assoc laws (ocomp laws (projWord laws Q V) f) (projWord laws P U) (projWord laws Q U), e2]

/-- A compressed map absorbs the projection of its source. -/
theorem compress_projWord_right (Q : R.LetterProjections base) (hQb : ∀ a, R.OBimod laws (Q a))
    (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a) {U V : List (Fin p)} (f : R.OMap (R.jflat base U) (R.jflat base V)) :
    ocomp laws (compress laws Q f) (projWord laws Q U) = compress laws Q f := by
  unfold compress
  rw [← ocomp_assoc, ← ocomp_assoc, projWord_idem laws Q hQb hQi U]

/-- A compressed map absorbs the projection of its target. -/
theorem compress_projWord_left (Q : R.LetterProjections base) (hQb : ∀ a, R.OBimod laws (Q a))
    (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a) {U V : List (Fin p)} (f : R.OMap (R.jflat base U) (R.jflat base V)) :
    ocomp laws (projWord laws Q V) (compress laws Q f) = compress laws Q f := by
  unfold compress
  rw [ocomp_assoc, projWord_idem laws Q hQb hQi V]

/-! ### The passage past a letter and its dual -/

/-- The cabled passage of a letter algebra past a letter and its dual is the passage of the one-letter word. -/
theorem heq_symm_passTwo (pass : R.Passages base) (hp : ∀ a b, R.OBimod laws (pass a b)) (a c : Fin p) :
    HEq (RecordDatum.symm laws pass a c) (passTwo laws pass (base c) [a]) := by
  refine (heq_ocast _ _ _).trans ?_
  unfold passTwo
  refine heq_ocomp (by simp [jflat]) rfl rfl
    (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl
      (heq_passWord_single pass hp _ a).symm) ?_
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  exact heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl
    (heq_passWord_single pass hp _ a).symm HEq.rfl

/-- A cast of the output passes a composite on the right. -/
theorem ocomp_ocast_rfl_left {u v w w' : List (Fin R.letters)} (h : w = w') (X : R.OMap v w) (M : R.OMap u v) :
    ocomp laws (ocast R rfl h X) M = ocast R rfl h (ocomp laws X M) := by
  subst h
  rfl

/-- The middle step of a cabled passage for a map between two words:
`(1_Y ⊗ (P ⊗ 1_w)) (X ⊗ 1_w) = ((1_Y ⊗ P) X) ⊗ 1_w`, across the reassociation. -/
theorem oid_otensor_passTwo_mid_map {H H' : List (Fin R.letters)} {Y : Fin R.letters} {w : List (Fin R.letters)}
    (P : R.OMap H H') (X : R.OMap (H ++ [Y]) ([Y] ++ H)) (hX : R.OBimod laws X) :
    ocomp laws (otensor laws (oid laws [Y]) (otensor laws P (oid laws w)))
        (ocast R rfl (List.append_assoc [Y] H w) (otensor laws X (oid laws w))) =
      ocast R rfl (List.append_assoc [Y] H' w)
        (otensor laws (ocomp laws (otensor laws (oid laws [Y]) P) X) (oid laws w)) := by
  have e := otensor_assoc laws (oid laws [Y]) P (oid laws w)
  have e' := (ocast_eq_iff _ _ _ _).mp e.symm
  rw [e', ← ocast_ocomp laws rfl _ _, otensor_ocomp_obimod laws _ _ _ _ hX (obimod_oid laws _), ocomp_oid_right]

/-- The inner step of the passage past a letter and its dual passes a map passing the physical letters. -/
theorem passTwo_inner_natural_of (π : R.Passages base) (hpb : ∀ a b, R.OBimod laws (π a b)) {U V : List (Fin p)}
    {f : R.OMap (R.jflat base U) (R.jflat base V)} (hf : R.OBimod laws f) (hn : R.PassNatural laws π f)
    (Y : Fin R.letters) :
    ocomp laws (otensor laws (oid laws [Y]) (otensor laws f (oid laws [R.dual Y])))
        (ocast R rfl (List.append_assoc [Y] (R.jflat base U) [R.dual Y])
          (otensor laws (passWord laws π Y U) (oid laws [R.dual Y]))) =
      ocomp laws (ocast R rfl (List.append_assoc [Y] (R.jflat base V) [R.dual Y])
          (otensor laws (passWord laws π Y V) (oid laws [R.dual Y])))
        (otensor laws (otensor laws f (oid laws [Y])) (oid laws [R.dual Y])) := by
  have hfY : R.OBimod laws (otensor laws f (oid laws [Y])) := obimod_otensor hf (obimod_oid laws _)
  rw [oid_otensor_passTwo_mid_map _ _ (obimod_passWord laws π hpb Y U), ← hn Y, otensor_ocomp_oid _ _ hfY,
    ocomp_ocast_rfl_left]

/-- **The passage past a letter and its dual passes a map passing the physical letters.** -/
theorem passTwo_natural_of (π : R.Passages base) (hpb : ∀ a b, R.OBimod laws (π a b)) {U V : List (Fin p)}
    {f : R.OMap (R.jflat base U) (R.jflat base V)} (hf : R.OBimod laws f) (hn : R.PassNatural laws π f)
    (Y : Fin R.letters) :
    ocomp laws (passTwo laws π Y V) (otensor laws (otensor laws f (oid laws [Y])) (oid laws [R.dual Y])) =
      ocomp laws (otensor laws (oid laws [Y]) (otensor laws (oid laws [R.dual Y]) f)) (passTwo laws π Y U) := by
  have h1f : R.OBimod laws (otensor laws (oid laws [R.dual Y]) f) := obimod_otensor (obimod_oid laws _) hf
  have hwD := obimod_passWord laws π hpb (R.dual Y) V
  have N0 := passTwo_inner_natural_of π hpb hf hn Y
  unfold passTwo
  rw [← ocomp_assoc, ← N0, ocomp_assoc laws (otensor laws (oid laws [Y]) (passWord laws π (R.dual Y) V)),
    ← oid_otensor_ocomp _ _ hwD, hn (R.dual Y), oid_otensor_ocomp _ _ h1f, ← ocomp_assoc]

/-- The projection of a one-letter word is the projection of the letter, up to the words. -/
theorem heq_projWord_single (Q : R.LetterProjections base) (hQb : ∀ a, R.OBimod laws (Q a)) (a : Fin p) :
    HEq (projWord laws Q [a]) (Q a) := by
  change HEq (ocast R (jflat_cons base a []).symm (jflat_cons base a []).symm
    (otensor laws (Q a) (projWord laws Q []))) (Q a)
  exact (heq_ocast _ _ _).trans ((heq_of_eq (otensor_oid_nil laws _ (hQb a).1)).trans (heq_ocast _ _ _))

/-- `(⊗Q_[a] ⊗ 1_Y) ⊗ 1_{Y^v}` is `Q_a ⊗ 1_{Y Y^v}`. -/
theorem heq_projWord_single_oid (Q : R.LetterProjections base) (hQb : ∀ a, R.OBimod laws (Q a)) (a : Fin p)
    (Y : Fin R.letters) :
    HEq (otensor laws (otensor laws (projWord laws Q [a]) (oid laws [Y])) (oid laws [R.dual Y]))
      (otensor laws (Q a) (oid laws [Y, R.dual Y])) := by
  refine (heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl
    (heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl (heq_projWord_single Q hQb a) HEq.rfl)
    HEq.rfl).trans ((heq_otensor_assoc _ _ _).trans ?_)
  exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))

variable (pass : R.Passages base) (Q : R.LetterProjections base)
  (hpb : ∀ a b, R.OBimod laws (pass a b)) (hQb : ∀ a, R.OBimod laws (Q a))
  (hnat : ∀ a b, ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])) =
    ocomp laws (otensor laws (oid laws [b]) (Q a)) (pass a b))
include hpb hQb hnat

/-- The inner step of the passage past a letter and its dual passes the projection of the word. -/
theorem passTwo_inner_natural (Y : Fin R.letters) (U : List (Fin p)) :
    ocomp laws (otensor laws (oid laws [Y]) (otensor laws (projWord laws Q U) (oid laws [R.dual Y])))
        (ocast R rfl (List.append_assoc [Y] (R.jflat base U) [R.dual Y])
          (otensor laws (passWord laws pass Y U) (oid laws [R.dual Y]))) =
      ocomp laws (ocast R rfl (List.append_assoc [Y] (R.jflat base U) [R.dual Y])
          (otensor laws (passWord laws pass Y U) (oid laws [R.dual Y])))
        (otensor laws (otensor laws (projWord laws Q U) (oid laws [Y])) (oid laws [R.dual Y])) :=
  passTwo_inner_natural_of pass hpb (obimod_projWord laws Q hQb U)
    (fun b => passWord_projWord_natural pass Q hpb hQb hnat b U) Y

/-- **The passage past a letter and its dual for the compressed passages**:
`passTwo_Q = passTwo ((⊗Q_U ⊗ 1) ⊗ 1)`. -/
theorem passTwo_compressPass (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a) (Y : Fin R.letters) (U : List (Fin p)) :
    passTwo laws (compressPass laws pass Q) Y U =
      ocomp laws (passTwo laws pass Y U)
        (otensor laws (otensor laws (projWord laws Q U) (oid laws [Y])) (oid laws [R.dual Y])) := by
  have hPU := obimod_projWord laws Q hQb U
  have hPY : R.OBimod laws (otensor laws (projWord laws Q U) (oid laws [Y])) :=
    obimod_otensor hPU (obimod_oid laws _)
  have hPP : ocomp laws (otensor laws (otensor laws (projWord laws Q U) (oid laws [Y])) (oid laws [R.dual Y]))
      (otensor laws (otensor laws (projWord laws Q U) (oid laws [Y])) (oid laws [R.dual Y])) =
      otensor laws (otensor laws (projWord laws Q U) (oid laws [Y])) (oid laws [R.dual Y]) := by
    rw [← otensor_ocomp_oid _ _ hPY, ← otensor_ocomp_oid _ _ hPU, projWord_idem laws Q hQb hQi U]
  have N0 := passTwo_inner_natural pass Q hpb hQb hnat Y U
  have N1 : ∀ {u : List (Fin R.letters)} (Z : R.OMap u ((R.jflat base U ++ [Y]) ++ [R.dual Y])),
      ocomp laws (otensor laws (oid laws [Y]) (otensor laws (projWord laws Q U) (oid laws [R.dual Y])))
          (ocomp laws (ocast R rfl (List.append_assoc [Y] (R.jflat base U) [R.dual Y])
            (otensor laws (passWord laws pass Y U) (oid laws [R.dual Y]))) Z) =
        ocomp laws (ocast R rfl (List.append_assoc [Y] (R.jflat base U) [R.dual Y])
            (otensor laws (passWord laws pass Y U) (oid laws [R.dual Y])))
          (ocomp laws (otensor laws (otensor laws (projWord laws Q U) (oid laws [Y])) (oid laws [R.dual Y])) Z) :=
    fun Z => (ocomp_assoc laws _ _ _).trans ((congrArg (fun t => ocomp laws t Z) N0).trans
      (ocomp_assoc laws _ _ _).symm)
  unfold passTwo
  rw [passWord_compressPass pass Q hpb hQb (R.dual Y) U, passWord_compressPass pass Q hpb hQb Y U,
    otensor_ocomp_oid _ _ hPY, ← ocomp_ocast_rfl_left,
    oid_otensor_ocomp _ _ (obimod_passWord laws pass hpb (R.dual Y) U)]
  simp only [← ocomp_assoc, N1, hPP]

/-- **The passage past a letter and its dual passes the projection of the word.** -/
theorem passTwo_projWord_natural (Y : Fin R.letters) (U : List (Fin p)) :
    ocomp laws (passTwo laws pass Y U)
        (otensor laws (otensor laws (projWord laws Q U) (oid laws [Y])) (oid laws [R.dual Y])) =
      ocomp laws (otensor laws (oid laws [Y]) (otensor laws (oid laws [R.dual Y]) (projWord laws Q U)))
        (passTwo laws pass Y U) :=
  passTwo_natural_of pass hpb (obimod_projWord laws Q hQb U)
    (fun b => passWord_projWord_natural pass Q hpb hQb hnat b U) Y

/-- **The passage of a letter algebra past a letter algebra, compressed**:
`passLetter_Q c [a] = passLetter c [a] (Q_a ⊗ 1)`. -/
theorem passLetter_compressPass (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a) (a c : Fin p) :
    passLetter laws (compressPass laws pass Q) c [a] =
      ocomp laws (passLetter laws pass c [a]) (otensor laws (Q a) (oid laws [base c, R.dual (base c)])) := by
  apply eq_of_heq
  refine (heq_passLetter_passTwo _ c [a]).trans ?_
  rw [passTwo_compressPass pass Q hpb hQb hnat hQi (base c) [a]]
  exact heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat])
    (heq_passLetter_passTwo pass c [a]).symm (heq_projWord_single_oid Q hQb a (base c))
/-- **The passage of a letter algebra past a letter algebra passes the range of the first.** -/
theorem passLetter_projWord_natural (a c : Fin p) :
    ocomp laws (passLetter laws pass c [a]) (otensor laws (Q a) (oid laws [base c, R.dual (base c)])) =
      ocomp laws (otensor laws (oid laws [base c, R.dual (base c)]) (Q a)) (passLetter laws pass c [a]) := by
  apply eq_of_heq
  have h := passTwo_projWord_natural pass Q hpb hQb hnat (base c) [a]
  refine (heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat])
    (heq_passLetter_passTwo pass c [a]) (heq_projWord_single_oid Q hQb a (base c)).symm).trans ?_
  refine (heq_of_eq h).trans ?_
  refine heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) ?_ (heq_passLetter_passTwo pass c [a]).symm
  refine (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl
    (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl (heq_projWord_single Q hQb a))).trans ?_
  refine (heq_otensor_assoc _ _ _).symm.trans ?_
  exact heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl


/-- **The cabled symmetry of the compressed passages**: `symm_Q a c = symm a c (Q_a ⊗ 1)`. -/
theorem symm_compressPass (hQi : ∀ a, ocomp laws (Q a) (Q a) = Q a) (a c : Fin p) :
    RecordDatum.symm laws (compressPass laws pass Q) a c =
      ocomp laws (RecordDatum.symm laws pass a c) (otensor laws (Q a) (oid laws [base c, R.dual (base c)])) := by
  apply eq_of_heq
  refine (heq_symm_passTwo _ (obimod_compressPass hpb hQb) a c).trans ?_
  rw [passTwo_compressPass pass Q hpb hQb hnat hQi (base c) [a]]
  exact heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat])
    (heq_symm_passTwo pass hpb a c).symm (heq_projWord_single_oid Q hQb a (base c))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
