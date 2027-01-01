module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardBlocks

/-!
# The supports of the blocks of the guarded roles from the tags of the coordinates

See Lemma 17.27. The projectors of the readers are
diagonal on the coordinates of the letters other than a typed `X`; a coordinate in the support of the projector of a
tag steps its labels by the tag, a coordinate of `A` has the grade of the tag and one of a typed `X` the transition of
its frame between its labels, and a line has one coordinate at each pair of labels it joins (`TagCoords`); with one
coordinate on every selected corner the coordinates of `A` on one projector are unique at their labels and those of `X`
at the same labels agree off the multiplicity strand (`TagCoordsU`). A tuple of a word of one or two letters in the
support of the projectors of the readers reads off its coordinates (`word_one_dec`, `word_two_dec`). Then the nonzero
entries of the block of a guarded role fit the label paths of the law (`guard_fit`) and the fibre block vanishes off the
law (`guard_law`), when the projectors of its ports step the labels of the coordinates in their supports as its law
prescribes. `GuardLaws` states that the configured
block of a guarded role vanishes off the grade law of the role at the transitions of its tags (`guardGradeLaw`): the
copy and the counit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Tuples of words of one and two letters -/

section Decomp

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k)

/-- **A tuple of a word of one letter in the support of a projector by position**: its coordinate, at the labels of
the path it fits, in the support of the projector of the position. -/
theorem word_one_dec {w : List (Fin n)} (x : Fin n) (hw : w = [x]) (P : PosFam (pdim Φ σ))
    (o : WordIdx (pdim Φ σ) w) (q : Path J₀ w) (hq : LabelsFit Φ σ w q o) (hne : InSupp (posOp w P) o) :
    ∃ t : Fin (pdim Φ σ x),
      toListS s w (tupCoords Φ σ crd s gr tup w o) =
        List.ofFn (fun j => crd (grT Φ σ gr x t, tupT Φ σ s tup x t j)) ∧
      coordLabels Φ σ x t = (lab q 0, lab q 1) ∧ InSupp (P 0 x) t := by
  subst hw
  obtain ⟨t, u⟩ := o
  obtain ⟨h1, -⟩ := hq
  refine ⟨t, ?_, ?_, (inSupp_posOp_cons hne).1⟩
  · rw [toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil]
  · rw [h1]
    simp [lab]

/-- **A tuple of a word of two letters in the support of a projector by position**: its two coordinates, at the
consecutive labels of the path it fits, in the supports of the projectors of their positions. -/
theorem word_two_dec {w : List (Fin n)} (x x' : Fin n) (hw : w = [x, x']) (P : PosFam (pdim Φ σ))
    (o : WordIdx (pdim Φ σ) w) (q : Path J₀ w) (hq : LabelsFit Φ σ w q o) (hne : InSupp (posOp w P) o) :
    ∃ (t₁ : Fin (pdim Φ σ x)) (t₂ : Fin (pdim Φ σ x')),
      toListS s w (tupCoords Φ σ crd s gr tup w o) =
        List.ofFn (fun j => crd (grT Φ σ gr x t₁, tupT Φ σ s tup x t₁ j)) ++
          List.ofFn (fun j => crd (grT Φ σ gr x' t₂, tupT Φ σ s tup x' t₂ j)) ∧
      coordLabels Φ σ x t₁ = (lab q 0, lab q 1) ∧ coordLabels Φ σ x' t₂ = (lab q 1, lab q 2) ∧
      InSupp (P 0 x) t₁ ∧ InSupp (P 1 x') t₂ := by
  subst hw
  obtain ⟨t₁, t₂, u⟩ := o
  obtain ⟨h1, h2, -⟩ := hq
  obtain ⟨hne₁, hne'⟩ := inSupp_posOp_cons hne
  refine ⟨t₁, t₂, ?_, ?_, ?_, hne₁, (inSupp_posOp_cons hne').1⟩
  · rw [toListS_tupCoords_cons, toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil]
  · rw [h1]
    simp [lab]
  · rw [h2]
    simp only [lab, List.length_cons, List.length_nil]
    rfl

end Decomp

/-! ## The tags of the coordinates -/

section Tags

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) {n : ℕ} {d : ℕ}
  (tagTr : Fin d → G) {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  [MulAction G J₀] (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ' : Fin T.letters → ι}
  (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)

/-- The strand of an odd letter that carries its multiplicity: the second strand of `X`, the third of `Xᵛ`. -/
def multIdx (b : Bool) : ℕ := if b then 2 else 1

/-- A typed `X` is not the letter `A`. -/
theorem letter_odd_ne_even (b : Bool) : ρ.letter (.odd b) ≠ ρ.letter .even := fun h => by
  have := ρ.letter_injective h
  simp at this

/-- **The tags of the coordinates** (Lemma 17.27): the projectors of the readers of the letters other than a typed `X`
are diagonal (`diag`); a coordinate of `A` on the projector of a tag has the grade of the tag (`grade`), a coordinate
of a typed `X` the transition `trXL` of its frame between its labels (`gradeX`); a coordinate of a sort letter in the
support of the projector of a tag steps its labels by the tag (`shift`) and those of a line have the unit grade
(`lineGrade`). On a typed `X` the projectors need not be diagonal: the readers of `X` are read on the label supports of
their range projections Lemma 17.27. -/
structure TagCoords (ρ : CompiledRoles T N W) (tagTr : Fin d → G) (trXL : Bool → J₀ → J₀ → G)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (Pt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ) :
    Prop where
  diag : ∀ x v s s', (∀ b, ρ.letter (.odd b) ≠ x) → Pt x v s s' ≠ 0 → s = s'
  grade : ∀ v s, Pt (ρ.letter .even) v s s ≠ 0 → grT Φ (someL σ') Fr.gr (ρ.letter .even) s = tagTr v
  gradeX : ∀ b s, grT Φ (someL σ') Fr.gr (ρ.letter (.odd b)) s =
    trXL b (coordLabels Φ (someL σ') (ρ.letter (.odd b)) s).1 (coordLabels Φ (someL σ') (ρ.letter (.odd b)) s).2
  shift : ∀ x v s, IsSortT ρ x → InSupp (Pt x v) s →
    (coordLabels Φ (someL σ') x s).2 = tagTr v • (coordLabels Φ (someL σ') x s).1
  lineGrade : ∀ ℓ s, grT Φ (someL σ') Fr.gr (ρ.letter (CompiledLetter.ofLine ℓ)) s = 1

/-- **The coordinates with one coordinate on every selected corner** (Lemma 17.27 with blocks of size one): the
coordinates of `A` on one projector are unique at their labels (`uniqA`) and those of a typed `X` at the same labels
agree off the multiplicity strand (`constX`). -/
structure TagCoordsU : Prop where
  uniqA : ∀ v s s', Pt (ρ.letter .even) v s s ≠ 0 → Pt (ρ.letter .even) v s' s' ≠ 0 →
    coordLabels Φ (someL σ') (ρ.letter .even) s = coordLabels Φ (someL σ') (ρ.letter .even) s' → s = s'
  constX : ∀ b s s', coordLabels Φ (someL σ') (ρ.letter (.odd b)) s = coordLabels Φ (someL σ') (ρ.letter (.odd b)) s' →
    ∀ j : Fin (sOf ρ (ρ.letter (.odd b))), j.val ≠ multIdx b →
      tupT Φ (someL σ') (sOf ρ) tup (ρ.letter (.odd b)) s j = tupT Φ (someL σ') (sOf ρ) tup (ρ.letter (.odd b)) s' j

variable {ρ tagTr trXL Fr tup Pt Pg}

/-- **A coordinate in the support of the projector of a tag steps its labels by the transition of the tag.** -/
theorem TagCoords.step (TC : TagCoords ρ tagTr trXL Fr tup Pt) (x : Fin T.letters) (v : Fin d)
    (s : Fin (pdim Φ (someL σ') x)) (hx : IsSortT ρ x) (h : InSupp (Pt x v) s) :
    (coordLabels Φ (someL σ') x s).2 = (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels Φ (someL σ') x s).1 :=
  TC.shift x v s hx h

/-- **A coordinate of `A` in the support of the projector of a tag is on its diagonal.** -/
theorem TagCoords.diag_a (TC : TagCoords ρ tagTr trXL Fr tup Pt) {v : Fin d}
    {s : Fin (pdim Φ (someL σ') (ρ.letter .even))} (h : InSupp (Pt (ρ.letter .even) v) s) :
    Pt (ρ.letter .even) v s s ≠ 0 := by
  obtain ⟨s', h | h⟩ := h
  · obtain rfl := TC.diag _ v s s' (letter_odd_ne_even ρ) h
    exact h
  · obtain rfl := TC.diag _ v s' s (letter_odd_ne_even ρ) h
    exact h

/-- **A coordinate of a typed `X` in the support of the projector of a tag has the transition of the frame** from its
left label to the step of that label by the tag. -/
theorem TagCoords.gradeX_on (TC : TagCoords ρ tagTr trXL Fr tup Pt) (b : Bool) (v : Fin d)
    (s : Fin (pdim Φ (someL σ') (ρ.letter (.odd b)))) (h : InSupp (Pt (ρ.letter (.odd b)) v) s) :
    grT Φ (someL σ') Fr.gr (ρ.letter (.odd b)) s =
      trXv tagTr trXL b (coordLabels Φ (someL σ') (ρ.letter (.odd b)) s).1 v := by
  rw [TC.gradeX b s, TC.shift _ v s (isSortT_odd ρ b) h]

end Tags

/-! ## The lines -/

section Lines

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ' : Fin T.letters → ι}

/-- **A coordinate of a line steps its labels by the line.** -/
theorem line_step (hL : LineDims ρ lineR Φ (someL σ')) (ℓ : LineLetter N)
    (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)))) :
    (coordLabels Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)) s).2 =
      lineR ℓ • (coordLabels Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)) s).1 := by
  have hpos : 0 < Fintype.card (Φ.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ))))
      (coordLabels Φ (someL σ') _ s).1 (coordLabels Φ (someL σ') _ s).2) :=
    Fintype.card_pos_iff.mpr ⟨((totEquiv Φ (someL σ') _).symm s).2⟩
  rw [hL ℓ] at hpos
  by_cases h : (coordLabels Φ (someL σ') _ s).2 = lineR ℓ (coordLabels Φ (someL σ') _ s).1
  · rw [Equiv.Perm.smul_def]
    exact h
  · rw [ite_eq_right h] at hpos
    exact absurd hpos (lt_irrefl 0)

end Lines

/-! ## The fit and the law of a guarded role -/

section Guard

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {e : Fin d ≃ Fin Dp}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **The projectors of the input readers of a guarded role** at the canonical configuration. -/
theorem inProj_guarded (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isGuardedRole k = true)
    (τ : Config d) :
    inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
        (Fin.castAdd T.letters (ρ.coupon k), refs₀) =
      portProj (roleProj (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ)) k)
        (portReaders (W := W) k.input) (refIdxTag refs₀) := by
  simp only [inProj, Fin.addCases_left, hinj, hk, ↓reduceIte]

/-- **The projectors of the output readers of a guarded role** at the canonical configuration. -/
theorem outProj_guarded (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isGuardedRole k = true)
    (τ : Config d) :
    outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
        (Fin.castAdd T.letters (ρ.coupon k), refs₀) =
      portProj (roleProj (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ)) k)
        (portReaders (W := W) (k.output ρ.words)) (fun j => refIdxTag refs₀ (nIn k + j)) := by
  simp only [outProj, Fin.addCases_left, hinj, hk, ↓reduceIte]

variable {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}

/-- **The nonzero entries of the block of a guarded role fit the label paths of the law**, when the projectors of its
input and output ports step the labels of the tuples on them as its law prescribes (`hin`, `hout`). -/
theorem guard_fit (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isGuardedRole k = true)
    (hin : ∀ (τ : Config d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))),
      LabelsFit Φ (someL σ') _ p i →
      InSupp (posOp _ (inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
        (Fin.castAdd T.letters (ρ.coupon k), refs₀))) i →
      StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 (lab p))
    (hout : ∀ (τ : Config d) (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
      (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      LabelsFit Φ (someL σ') _ q o →
      InSupp (posOp _ (outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
        (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) o →
      StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 (lab q))
    (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k (refConfig (List.ofFn t, List.ofFn t) refs) (p 0) o i ≠ 0) :
    LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i := by
  set τ := refConfig (List.ofFn t, List.ofFn t) refs
  obtain ⟨⟨q', hq0, hql, hqf⟩, ⟨p', hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) (p 0) (endOf ρ tagTr lineR k τ (p 0)) o i hne
  obtain ⟨hq0', hql', hsp, hsq⟩ := adm_of_fibreLaw ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t)
    (Fin.castAdd T.letters (ρ.coupon k), refs) p q hlaw
  rw [atomCs_coupon, hinj] at hsp hsq
  have hend := last_eq_endOf ρ roleOf tagTr lineR hinj k hk _ refs p q hlaw
  have hsp' := hin τ p' i hpf hi
  have hsq' := hout τ q' o hqf ho
  have hlenI := roleCs_in_length ρ tagTr lineR k τ
  have hlenO := roleCs_out_length' ρ tagTr lineR k τ
  have hpp : p = p' := by
    refine path_eq_of_lab_le fun j hj => ?_
    refine steps_unique_all _ (lab p) (lab p') (roleCs_in_isSome ρ tagTr lineR k hk τ) hsp hsp' ?_ j (by omega)
    rw [hlenI, lab_last, lab_last, hend, hpl]
  have hqq : q = q' := by
    refine path_eq_of_lab_le fun j hj => ?_
    refine steps_unique _ (lab q) (lab q') (role_out_fixed lineR (tagSteps tagTr) ρ k hk τ) hsq hsq' ?_ ?_ j
      (by omega)
    · rw [lab_zero, lab_zero, hq0', hq0]
    · rw [hlenO, lab_last, lab_last, hql', hend, hql]
  rw [hpp, hqq]
  exact ⟨hqf, hpf⟩

/-- **The fibre block of a guarded role vanishes off the law** at tuples fitting label paths with common ends, when
its family at the points of the tags is the configured family (`hΨ`), the families of the coupons read no tags
(`hFc`), and the projectors of its ports step the labels as its law prescribes (`hin`, `hout`). -/
theorem guard_law (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isGuardedRole k = true)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hin : ∀ (τ : Config d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))),
      LabelsFit Φ (someL σ') _ p i →
      InSupp (posOp _ (inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
        (Fin.castAdd T.letters (ρ.coupon k), refs₀))) i →
      StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 (lab p))
    (hout : ∀ (τ : Config d) (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
      (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      LabelsFit Φ (someL σ') _ q o →
      InSupp (posOp _ (outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
        (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) o →
      StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 (lab q))
    (refs : TagRefs) (h : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S) :
    ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))), EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon k), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon k), refs) t p o i = 0 := by
  intro t p q hE hlaw o i ho hi
  by_contra hne
  apply hlaw
  have e1 : tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon k), refs) t p =
      kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))) (p 0)
          (p (Fin.last _)) *
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)))
          (ptAt Φ (someL σ') Pg (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)))
          (Fam (cfgList (refConfig (List.ofFn t, List.ofFn t) refs))) (Fin.castAdd T.letters (ρ.coupon k), refs₀)
          (p 0) (p (Fin.last _)) *
        (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))) (p 0)
          (p (Fin.last _)))ᴴ := by
    unfold tagBlock
    rw [hΨ t _ h, cfgFamily_canon ρ roleOf Φ (someL σ') Pt Pg Fam hFc]
  rw [e1] at hne
  obtain ⟨-, -, hpo, hpi⟩ := cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam
    (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)) (Fin.castAdd T.letters (ρ.coupon k), refs₀) (p 0)
    (p (Fin.last _)) o i hne
  have hsp := hin _ p i hi hpi
  have hsq := hout _ q o ho hpo
  have hcs : atomCs lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) =
      roleCs lineR (tagSteps tagTr) ρ.words k (refConfig (List.ofFn t, List.ofFn t) refs) := by
    rw [atomCs_coupon, hinj]
  refine (fibreLaw_eq_some lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
    (Fin.castAdd T.letters (ρ.coupon k), refs) ?_ ?_ p q).2 ⟨hE.1, hE.2, ?_, ?_⟩
  · rw [hcs]
    exact role_out_fixed lineR (tagSteps tagTr) ρ k hk _
  · rw [hcs]
    exact roleCs_out_length' ρ tagTr lineR k _
  · rw [hcs]
    exact hsp
  · rw [hcs]
    exact hsq

/-- **The grade law of a guarded role** at the transitions `(g, g₁, g₂)` of its tags: the input grade of the copy is the
product of its output grades, and the counit reads the unit transition. The roles on a typed `X` read their `X` ports
at the transitions of their frames and carry no law at the transitions of their tags. -/
def guardGradeLaw : CompiledRole N W → G × G × G → Prop
  | .copy, g => g.1 = g.2.2 * g.2.1
  | .counit, g => g.1 = 1
  | _, _ => True

/-- **The configured blocks keep the grade laws of their roles**: the block of a guarded role between the projectors
of the readers at the tags of a configuration vanishes off the grade law of the role at the transitions of the
tags. -/
structure GuardLaws : Prop where
  law : ∀ (k : CompiledRole N W) (τ : Config d) (l : J₀) o i,
    guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0 → guardGradeLaw k (tagTr τ.1, tagTr τ.2.1, tagTr τ.2.2)

end Guard

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
