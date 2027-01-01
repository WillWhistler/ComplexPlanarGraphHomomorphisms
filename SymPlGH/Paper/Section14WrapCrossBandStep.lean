module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Band

/-!
# Rule 2 at the outer letter of a band after an arbitrary gate (Lemma 14.51, a whole string wrapping a disc)

When a whole string `Y` wraps a disc `Δ'` with a port crossed by the string (a crossing wrap), the term of the wrap is a
gate `G` (the cups of the string beside the identity of the port, then the crossings beside the identity of the dual
string) followed by the identities of the string and of its dual around the term of `Δ'`. Rule 2 is applied once for
each letter, from the outside in: at the outer letter `a` of the string (and its dual `b` at the right end) the
identities around `Δ'` are, at the lifts, the identities of `a` and `b` around the identities of the rest of the string
around `Δ'` (`unitL_bandWU`, for a wrapped disc with any port), so the value of the wrap at a station is `Ω` of the
gate at the value of the identities of the rest of the string around `Δ'` (`stationRow_crossBand_step`).

* `unitL_bandWU`: **the identities of a string around a disc with any port, regrouped at the outer letter**;
* `bandWLab`: the labels of the regrouped identities;
* `stationRow_crossBand_step`: **Rule 2 at the outer letter of a string after an arbitrary gate**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

section CrossBand

variable {a b : Fin n} {l r u w : List (Fin n)}

variable (T act) in
/-- **The labels of the identities of the rest of a string around a disc, between the outer letter and its dual**:
the labels `1` at the identities, the labels `ℓY` of the disc, and consistent lists at the tensor nodes. -/
def bandWLab (ρ : H) (IL : Expr S l l) (IR : Expr S r r) (Y : Expr S u w) (nIL : NatOne (laws := laws) T mat A IL)
    (nIR : NatOne (laws := laws) T mat A IR) (ℓY : Expr.Labels R.Perms readers Y) :
    Expr.Labels R.Perms readers (Expr.tensor IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r))) :=
  tensorLab T act (leftLift T.σ [b] ρ) IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r)) (natLab IL nIL)
    (tensorLab T act (leftLift T.σ [b] ρ) Y IR ℓY (natLab IR nIR))

theorem bandWLab_consistent (hA : TwistLaws R A act) (ρ : H) (IL : Expr S l l) (IR : Expr S r r) (Y : Expr S u w)
    (nIL : NatOne (laws := laws) T mat A IL) (nIR : NatOne (laws := laws) T mat A IR)
    (ℓY : Expr.Labels R.Perms readers Y)
    (hY : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
      (leftLift T.σ r (leftLift T.σ [b] ρ)) Y ℓY) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ [b] ρ)
      (Expr.tensor IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r)))
      (bandWLab (b := b) T act ρ IL IR Y nIL nIR ℓY) :=
  tensorLab_consistent _ _ _ _ _ (natLab_consistent hA IL nIL _)
    (tensorLab_consistent _ _ _ _ _ hY (natLab_consistent hA IR nIR _))

set_option maxHeartbeats 1600000 in
/-- **The identities of a string around a disc with any port are, at the lifts, the identities of its outer letter
and its dual around the identities of the rest of the string around the disc**, at consistent labels, on equal words:
`IL₁` and `IR₁` are trees of natural coupons of value `1` on the string `a l` and its dual `r b`, and `IL`, `IR` such
trees on `l` and `r`. -/
theorem unitL_bandWU (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (IL₁ : Expr S ([a] ++ l) ([a] ++ l)) (IL : Expr S l l) (IR : Expr S r r)
    (IR₁ : Expr S (r ++ [b]) (r ++ [b])) (Y : Expr S u w) (nIL₁ : NatOne (laws := laws) T mat A IL₁)
    (nIL : NatOne (laws := laws) T mat A IL) (nIR : NatOne (laws := laws) T mat A IR)
    (nIR₁ : NatOne (laws := laws) T mat A IR₁)
    (ℓW : Expr.Labels R.Perms readers (Expr.tensor IL₁
      (Expr.tensor Y IR₁ : Expr S (u ++ (r ++ [b])) (w ++ (r ++ [b])))))
    (hW : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor IL₁
      (Expr.tensor Y IR₁ : Expr S (u ++ (r ++ [b])) (w ++ (r ++ [b])))) ℓW) :
    HEq (T.unitL laws mat A readers hreaders ρ (Expr.tensor IL₁
        (Expr.tensor Y IR₁ : Expr S (u ++ (r ++ [b])) (w ++ (r ++ [b])))) ℓW)
      (T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id [a])
        (Expr.tensor (Expr.tensor IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r))) (Expr.id [b])))
        (LiftedLetters.sandLab [a] [b] _ (bandWLab (b := b) T act ρ IL IR Y nIL nIR ℓW.2.2.2.1))) := by
  have hY := hW.2.1.1
  have hY' := hY
  rw [leftLift_append] at hY'
  -- the identities of the string as plain identities
  have h0 : T.unitL laws mat A readers hreaders ρ (Expr.tensor IL₁
        (Expr.tensor Y IR₁ : Expr S (u ++ (r ++ [b])) (w ++ (r ++ [b])))) ℓW =
      T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id ([a] ++ l))
        (Expr.tensor Y (Expr.id (r ++ [b])))) (LiftedLetters.sandLab ([a] ++ l) (r ++ [b]) Y ℓW.2.2.2.1) := by
    refine unitL_tensor_congr hA hT ρ _ _ _ _ ℓW _ hW (T.sandLab_consistent laws hA ρ _ _ Y _ hY) ?_ ?_ ?_
    · rw [nIL₁.unitL_eq_one hA hT _ _ hW.1]
      exact (unitL_id_one hA _ _).symm
    · have hS0 := T.sandLab_consistent laws hA ρ ([a] ++ l) (r ++ [b]) Y _ hY
      refine unitL_tensor_congr hA hT ρ _ _ _ _ ℓW.2.2 _ hW.2.1 hS0.2.1 rfl ?_ ?_
      · rw [nIR₁.unitL_eq_one hA hT _ _ hW.2.1.2.1]
        exact (unitL_id_one hA _ _).symm
      · rw [nIR₁.top_eq_one hA _ _ hW.2.1.2.1]
        rfl
    · change ℓW.2.2.1 = Expr.top Y ℓW.2.2.2.1
      rw [hW.2.1.2.2, nIR₁.top_eq_one hA _ _ hW.2.1.2.1, RecordDatum.act_one_right laws hA, mul_one]
  rw [h0]
  -- reassociate
  have hN := T.sandLab_consistent laws hA ρ [a] [b] _ _
    (T.sandLab_consistent laws hA (leftLift T.σ [b] ρ) l r Y ℓW.2.2.2.1 hY')
  refine (T.heq_unitL_sandwich_assoc laws hA hT ρ [a] l r [b] rfl rfl Y _
    (T.sandLab_consistent laws hA ρ _ _ Y _ hY) _ hN rfl).trans ?_
  -- the identities of the rest of the string
  refine T.heq_unitL_sandwich laws hA hT ρ [a] [b] rfl rfl _ _ _ _ hN
    (T.sandLab_consistent laws hA ρ [a] [b] _ _ (bandWLab_consistent hA ρ IL IR Y nIL nIR _ hY'))
    (heq_of_eq ?_) ?_
  · refine unitL_tensor_congr hA hT _ _ _ _ _ _ _ hN.2.1.1
      (bandWLab_consistent hA ρ IL IR Y nIL nIR _ hY') ?_ ?_ ?_
    · exact (unitL_id_one hA _ _).trans (nIL.unitL_eq_one hA hT _ _ (natLab_consistent hA IL nIL _)).symm
    · refine unitL_tensor_congr hA hT _ _ _ _ _ _ _ hN.2.1.1.2.1
        (tensorLab_consistent _ _ _ _ _ hY' (natLab_consistent hA IR nIR _)) rfl ?_ ?_
      · exact (unitL_id_one hA _ _).trans (nIR.unitL_eq_one hA hT _ _ (natLab_consistent hA IR nIR _)).symm
      · exact (nIR.top_eq_one hA ρ _ (natLab_consistent hA IR nIR ρ)).symm
    · show Expr.top Y ℓW.2.2.2.1 = Expr.top Y ℓW.2.2.2.1 *
        act (nodeTwist T.σ u w (leftLift T.σ r (leftLift T.σ [b] ρ))) (Expr.top IR (natLab IR nIR))
      rw [nIR.top_eq_one hA ρ _ (natLab_consistent hA IR nIR ρ), RecordDatum.act_one_right laws hA, mul_one]
  · show Expr.top Y ℓW.2.2.2.1 = Expr.top IL (natLab IL nIL) *
      act (nodeTwist T.σ l l (leftLift T.σ (w ++ r) (leftLift T.σ [b] ρ))) (Expr.top Y ℓW.2.2.2.1 *
        act (nodeTwist T.σ u w (leftLift T.σ r (leftLift T.σ [b] ρ))) (Expr.top IR (natLab IR nIR)))
    rw [nIL.top_eq_one hA ρ _ (natLab_consistent hA IL nIL ρ), nIR.top_eq_one hA ρ _ (natLab_consistent hA IR nIR ρ),
      RecordDatum.act_one_right laws hA, mul_one, one_mul, nodeTwist_self, RecordDatum.one_act laws hA]

set_option maxHeartbeats 1600000 in
/-- **Rule 2 at the outer letter of a string after an arbitrary gate** (Lemma 14.51, applied once for each letter from
the outside in): let the term of a disc be a gate `G` followed by the identities `IL₁` of the string `a l` and `IR₁` of
its dual `r b` around a disc `Y : u → w`, the source read along `h`. At consistent labels, the letters of the front being
lines, the value at the station `c` is `Ω` (the map of the wrap with the gate `G`) of the value of the identities `IL`
of `l` and `IR` of `r` around `Y` (at the labels `bandWLab`) at the image `c₂` of `c` under the matching of `b`. -/
theorem stationRow_crossBand_step {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {P : List (Fin n)}
    (G : Expr S P ([a] ++ ((l ++ (u ++ r)) ++ [b])))
    (IL₁ : Expr S ([a] ++ l) ([a] ++ l)) (IL : Expr S l l) (IR : Expr S r r)
    (IR₁ : Expr S (r ++ [b]) (r ++ [b])) (Y : Expr S u w)
    (h : ([a] ++ l) ++ (u ++ (r ++ [b])) = [a] ++ ((l ++ (u ++ r)) ++ [b]))
    (nIL₁ : NatOne (laws := laws) T mat A IL₁) (nIL : NatOne (laws := laws) T mat A IL)
    (nIR : NatOne (laws := laws) T mat A IR) (nIR₁ : NatOne (laws := laws) T mat A IR₁)
    (μ : Expr.Labels R.Perms readers (Expr.comp G (SymPlGH.Record.Direct.castSource h
      (Expr.tensor IL₁ (Expr.tensor Y IR₁ : Expr S (u ++ (r ++ [b])) (w ++ (r ++ [b])))))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp G
      (SymPlGH.Record.Direct.castSource h
        (Expr.tensor IL₁ (Expr.tensor Y IR₁ : Expr S (u ++ (r ++ [b])) (w ++ (r ++ [b])))))) μ)
    (ℓR : Expr.Labels R.Perms readers
      (Expr.tensor IL₁ (Expr.tensor Y IR₁ : Expr S (u ++ (r ++ [b])) (w ++ (r ++ [b])))))
    (hR : castSourceLab h _ ℓR = μ.2.2)
    (i : Fin (readers a)) (j : Fin (readers b)) (tX : TSel readers) (htX : tX.letters = l ++ (w ++ r))
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨a, i⟩] ++ (tX ++ [⟨b, j⟩]))
      (leftLift T.σ ([a] ++ ((l ++ (w ++ r)) ++ [b])) ρ), M.isLine x.1)
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [b] ρ) b j] c = some c₂)
    (hw : TSel.letters ([⟨a, i⟩] ++ (tX ++ [⟨b, j⟩])) = ([a] ++ l) ++ (w ++ (r ++ [b]))) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp G (SymPlGH.Record.Direct.castSource h
        (Expr.tensor IL₁ (Expr.tensor Y IR₁ : Expr S (u ++ (r ++ [b])) (w ++ (r ++ [b])))))) μ
        ([⟨a, i⟩] ++ (tX ++ [⟨b, j⟩])) hw c =
      wrapMap ML T mat A readers hreaders
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ G μ.2.1 1 1))
        ρ (leftLift T.σ ((l ++ (w ++ r)) ++ [b]) ρ)
        (Expr.top (Expr.tensor IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r)))
          (bandWLab (b := b) T act ρ IL IR Y nIL nIR ℓR.2.2.2.1)) a b (l ++ (u ++ r)) i j c c₂
        (stationRow ML T mat A readers hreaders (leftLift T.σ [b] ρ)
          (Expr.tensor IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r)))
          (bandWLab (b := b) T act ρ IL IR Y nIL nIR ℓR.2.2.2.1) tX htX c₂) := by
  have hR' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ _ ℓR :=
    (castSourceLab_consistent_iff ρ h _ ℓR).mp (by rw [hR]; exact hc.2.1)
  have hY' := hR'.2.1.1
  rw [leftLift_append] at hY'
  have hS := T.sandLab_consistent laws hA ρ [a] [b] _ _ (bandWLab_consistent hA ρ IL IR Y nIL nIR _ hY')
  have hC := compLab_consistent ρ G _ μ.2.1 _ hc.1 hS
  rw [stationRow_eq_of_heq_unitL ML ρ (v' := [a] ++ ((l ++ (w ++ r)) ++ [b])) (by simp only [List.append_assoc]) _
    (Expr.comp G (Expr.tensor (Expr.id [a]) (Expr.tensor (Expr.tensor IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r)))
      (Expr.id [b])))) μ _ ?_ _ hw c]
  · exact rule2 hA hT ρ a b G _ _ hC i j tX htX hl c c₂ hc₂
  · rw [T.unitL_comp hA ρ _ _ μ hc, T.unitL_comp hA ρ _ _ _ hC]
    refine heq_mul_words (by simp only [List.append_assoc]) rfl rfl ?_ HEq.rfl
    rw [← hR]
    exact (castSourceLab_unitL ρ h _ ℓR).trans
      (unitL_bandWU hA hT ρ IL₁ IL IR IR₁ Y nIL₁ nIL nIR nIR₁ ℓR hR')

end CrossBand

end SymPlGH.Paper.StepsDiscs
