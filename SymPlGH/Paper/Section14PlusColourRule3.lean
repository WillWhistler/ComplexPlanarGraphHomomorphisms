module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3CloseInst
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3RotateInst
public import SymPlGH.Paper.Section14PlusColourTurnKinds

/-!
# Rule 3 at the pairings of `D⁺` with the readers of the paired disc replaced (proof of Lemma 14.36)

The expansion of a pairing of a closing (or of a rotation) of `D⁺` is the expansion `eD` of the paired disc followed by
the read cap of the word of the port (the expanded pairing of the rotation) between products of identities
(`closeTermE`, `rotTermE`). When the readers at a set `Q` of coordinates are replaced by identities and `Q` misses the
readers of the cap, the expression with the readers replaced is the same composite with the readers of `eD` at the
shifted coordinates replaced (`closeTermE_dropReads`, `rotTermE_dropReads`). Rule 3 holds at every paired expression
(`plusClose_rule3_any`, `plusRotate_rule3_any`), in particular at `eD` with its readers replaced.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

/-! ## Replacing readers off the readers of the cap -/

section Drop

variable {n : ℕ} {S : CouponSignature n}

/-- **No reader is replaced when `Q` is false at every reader slot of the expression.** -/
theorem dropReads_eq_self_of_readSlots : ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v),
    (∀ p ∈ readSlots e, Q p = false) → dropReads Q e = e
  | _, _, _, .coupon _, _ => rfl
  | _, _, _, .id _, _ => rfl
  | Q, _, _, .read a, h => by
      change readOrId (Q 1) a = Expr.read a
      rw [h 1 (List.mem_singleton_self _)]
      rfl
  | Q, _, _, .comp f g, h => by
      change Expr.comp (dropReads _ f) (dropReads _ g) = Expr.comp f g
      rw [dropReads_eq_self_of_readSlots _ f (fun p hp => h _ (List.mem_append_left _ (List.mem_map_of_mem hp))),
        dropReads_eq_self_of_readSlots _ g (fun p hp => h _ (List.mem_append_right _ (List.mem_map_of_mem hp)))]
  | Q, _, _, .tensor f g, h => by
      change Expr.tensor (dropReads _ f) (dropReads _ g) = Expr.tensor f g
      rw [dropReads_eq_self_of_readSlots _ f (fun p hp => h _ (List.mem_append_left _ (List.mem_map_of_mem hp))),
        dropReads_eq_self_of_readSlots _ g (fun p hp => h _ (List.mem_append_right _ (List.mem_map_of_mem hp)))]

/-- The products of identities read nothing. -/
theorem readLetters_leafIdent : ∀ w : List (Fin n), Expr.readLetters (leafIdent S w) = []
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
      change Expr.readLetters (Expr.id (S := S) [a]) ++ Expr.readLetters (leafIdent S (b :: w)) = []
      rw [readLetters_leafIdent (b :: w)]
      rfl

end Drop

section Pairings

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (D₀ : RecordDatum L)
  (lo : SymPlGH.Record.Direct.Letter → Fin D₀.letters)
  (hdual : ∀ a, lo (SymPlGH.Record.Direct.dualLetter a) = D₀.dual (lo a))

/-- **The expression of a pairing of a closing with the readers at `Q` replaced**, when `Q` misses the readers of the
cap: the expansion of the paired disc with its readers at the shifted coordinates replaced, followed by the same cap. -/
theorem closeTermE_dropReads {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (w : SymPlGH.Record.Direct.Word)
    (eD : Expr D₀.signature p (Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm))) (Q : ℕ → Bool)
    (hQ : ∀ i ∈ readSlots (Expr.tensor (leafIdent D₀.signature Lm)
      (Expr.tensor (SymPlGH.Record.Direct.readCap lo (letterCapOf lo hdual) w) (leafIdent D₀.signature Rm))),
      Q (i + (1 + Expr.arity eD)) = false) :
    dropReads Q (closeTermE D₀ lo hdual Lm Rm w eD) = closeTermE D₀ lo hdual Lm Rm w (dropReads (fun i => Q (i + 1)) eD) := by
  change Evaluation.Odd.Record.Expr.comp (dropReads _ eD) (dropReads _ _) = Evaluation.Odd.Record.Expr.comp _ _
  rw [dropReads_eq_self_of_readSlots _ _ hQ]

/-- **The expression of a pairing of a rotation with the readers at `Q` replaced**, when `Q` misses the readers of the
expanded pairing: the expansion of the paired disc with its readers at the shifted coordinates replaced, followed by the
same pairing. -/
theorem rotTermE_dropReads {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (Y : SymPlGH.Record.Direct.Word)
    (eD : Expr D₀.signature p (Lm ++ (rotWord D₀ lo Y ++ Rm))) (Q : ℕ → Bool)
    (hQ : ∀ i ∈ readSlots (Expr.tensor (leafIdent D₀.signature Lm)
      (Expr.tensor (rotCapE D₀ lo hdual Y) (leafIdent D₀.signature Rm))), Q (i + (1 + Expr.arity eD)) = false) :
    dropReads Q (rotTermE D₀ lo hdual Lm Rm Y eD) = rotTermE D₀ lo hdual Lm Rm Y (dropReads (fun i => Q (i + 1)) eD) := by
  change Evaluation.Odd.Record.Expr.comp (dropReads _ eD) (dropReads _ _) = Evaluation.Odd.Record.Expr.comp _ _
  rw [dropReads_eq_self_of_readSlots _ _ hQ]

/-- **The letters read by the cap of a closing** are those of the word `w^∨ w` of the cap. -/
theorem readLetters_closeTail (Lm Rm : List (Fin D₀.letters)) (w : SymPlGH.Record.Direct.Word) :
    Expr.readLetters (Expr.tensor (leafIdent D₀.signature Lm)
      (Expr.tensor (SymPlGH.Record.Direct.readCap lo (letterCapOf lo hdual) w) (leafIdent D₀.signature Rm))) =
      (WordNode.dualWord w ++ w).map lo := by
  change Expr.readLetters (leafIdent D₀.signature Lm) ++ (Expr.readLetters (SymPlGH.Record.Direct.readCap lo
    (letterCapOf lo hdual) w) ++ Expr.readLetters (leafIdent D₀.signature Rm)) = _
  rw [readLetters_leafIdent, readLetters_leafIdent, readLetters_readCap _ (readSlots_letterCapOf _ _)]
  simp

/-- **The letters read by the expanded pairing of a rotation** are letters of its word `Y^∨ Y`. -/
theorem readLetters_rotCapE : ∀ (Y : SymPlGH.Record.Direct.Word), ∀ a ∈ Expr.readLetters (rotCapE D₀ lo hdual Y),
    a ∈ rotWord D₀ lo Y
  | [], a, ha => by simp [rotCapE, Expr.readLetters] at ha
  | [x], a, ha => by
      have e : Expr.readLetters (rotCapE D₀ lo hdual [x]) = (WordNode.dualWord [x] ++ [x]).map lo :=
        readLetters_readCap _ (readSlots_letterCapOf _ _) _
      rw [e] at ha
      exact ha
  | x :: y :: Y, a, ha => by
      change a ∈ (Expr.readLetters (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo)) ++
          (Expr.readLetters (SymPlGH.Record.Direct.readCap lo (letterCapOf lo hdual) [x]) ++
            Expr.readLetters (leafIdent D₀.signature ((y :: Y).map lo)))) ++
        Expr.readLetters (SymPlGH.Record.Direct.castSource (rotWord_mid D₀ lo y Y) (rotCapE D₀ lo hdual (y :: Y))) at ha
      rw [readLetters_leafIdent, readLetters_leafIdent, readLetters_readCap _ (readSlots_letterCapOf _ _),
        readLetters_castSource] at ha
      simp only [List.nil_append, List.append_nil, List.mem_append] at ha
      rw [rotWord]
      rcases ha with ha | ha
      · exact List.mem_append_right _ (List.mem_append_left _ ha)
      · have h := readLetters_rotCapE (y :: Y) a ha
        rw [rotWord_eq, List.map_append, List.mem_append] at h
        rcases h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_right _ h)

/-- **The letters read by the tail of a pairing of a rotation** are letters of its word `Y^∨ Y`. -/
theorem readLetters_rotTail (Lm Rm : List (Fin D₀.letters)) (Y : SymPlGH.Record.Direct.Word) :
    ∀ a ∈ Expr.readLetters (Expr.tensor (leafIdent D₀.signature Lm)
      (Expr.tensor (rotCapE D₀ lo hdual Y) (leafIdent D₀.signature Rm))), a ∈ rotWord D₀ lo Y := by
  intro a ha
  change a ∈ Expr.readLetters (leafIdent D₀.signature Lm) ++ (Expr.readLetters (rotCapE D₀ lo hdual Y) ++
    Expr.readLetters (leafIdent D₀.signature Rm)) at ha
  rw [readLetters_leafIdent, readLetters_leafIdent] at ha
  simp only [List.nil_append, List.append_nil] at ha
  exact readLetters_rotCapE D₀ lo hdual Y a ha

end Pairings

/-! ## Rule 3 at every paired expression -/


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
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
/-- The datum letters of the duals of the letters of the expansion. -/
local notation "𝐡𝐝" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

set_option maxHeartbeats 4000000 in
/-- **Rule 3 at a pairing of a closing of `D⁺`, at every paired expression** (Lemma 14.52): as `plusDisc_close_rule3`,
for every expression `eD` of the paired disc, in particular its expansion with readers replaced by identities. -/
theorem plusClose_rule3_any (Lw Rw w : SymPlGH.Record.Direct.Word) {u : List (Fin (plusRD X R ex).letters)}
    (eD : Expr (plusRD X R ex).signature u (Lw.map (plusLo X R ex) ++
      ((WordNode.dualWord w ++ w).map (plusLo X R ex) ++ Rw.map (plusLo X R ex)))) :
    ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
      (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (closeTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝)
        (Lw.map (plusLo X R ex)) (Rw.map (plusLo X R ex)) (w) eD))
      (tw₁ tw₃ : TSel (𝐫𝐝)) (h₁ : TSel.letters tw₁ = Lw.map (plusLo X R ex))
      (h₃ : TSel.letters tw₃ = Rw.map (plusLo X R ex)),
      (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
        ((plusRD X R ex).toMirrors (closeTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex))
          (Rw.map (plusLo X R ex)) (w) eD))
        ((plusRD X R ex).labelsToMirrors _ μ) →
      (∀ a ∈ Lw.map (plusLo X R ex) ++ ((WordNode.dualWord (w) ++
        w).map (plusLo X R ex) ++ Rw.map (plusLo X R ex)), ∀ l,
        (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l a)) →
      (stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
          ((plusRD X R ex).toMirrors (closeTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex))
            (Rw.map (plusLo X R ex)) (w) eD))
          ((plusRD X R ex).labelsToMirrors _ μ) (tw₁ ++ tw₃) (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
        capConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
            ((w).map (plusLo X R ex)).reverse
            ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselOfReads _ μ.2.2.2.2.2.1.2.1)
              (leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord (w) ++
                w).map (plusLo X R ex))
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
            (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
              (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) •
          stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ ((plusRD X R ex).toMirrors eD)
            ((plusRD X R ex).labelsToMirrors eD μ.2.1) (tw₁ ++ (tselOfReads _ μ.2.2.2.2.2.1.2.1 ++ tw₃))
            (by rw [tsel_letters_append, tsel_letters_append, h₁, letters_tselOfReads, h₃]) c) ∧
      ((stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
          ((plusRD X R ex).toMirrors (closeTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex))
            (Rw.map (plusLo X R ex)) (w) eD))
          ((plusRD X R ex).labelsToMirrors _ μ) (tw₁ ++ tw₃) (by rw [tsel_letters_append, h₁, h₃]; rfl) c ≠ 0 ↔
        capConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
            ((w).map (plusLo X R ex)).reverse
            ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselOfReads _ μ.2.2.2.2.2.1.2.1)
              (leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord (w) ++
                w).map (plusLo X R ex))
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
            (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
              (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) ≠ 0 ∧
          stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ ((plusRD X R ex).toMirrors eD)
            ((plusRD X R ex).labelsToMirrors eD μ.2.1) (tw₁ ++ (tselOfReads _ μ.2.2.2.2.2.1.2.1 ++ tw₃))
            (by rw [tsel_letters_append, tsel_letters_append, h₁, letters_tselOfReads, h₃]) c ≠ 0) ∧
      (LegsAgree (plusLoopCaps X R ex) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
          ((w).map (plusLo X R ex)).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselOfReads _ μ.2.2.2.2.2.1.2.1)
            (leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord (w) ++
              w).map (plusLo X R ex))
              (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
          (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
            (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) →
        capConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
            ((w).map (plusLo X R ex)).reverse
            ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (tselOfReads _ μ.2.2.2.2.2.1.2.1)
              (leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord (w) ++
                w).map (plusLo X R ex))
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
            (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
              (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) ≠ 0)) :=
  fun ρ c μ tw₁ tw₃ h₁ h₃ hc hl =>
    ⟨stationRow_mirrors_close (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (plusLoopCaps X R ex) (fun _ => rfl)
      (fun _ => rfl) (plusMLs X R ex) (lemma_14_52_printed X R ex).1 (plusTwist_lawsAct X R ex)
      (plus_twistsLettersU X R ex) ρ _ _ _ eD μ hc tw₁ tw₃ h₁ h₃ hl c,
    stationRow_mirrors_close_ne_zero_iff (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (plusLoopCaps X R ex)
      (fun _ => rfl) (fun _ => rfl) (plusMLs X R ex) (lemma_14_52_printed X R ex).1 (plusTwist_lawsAct X R ex)
      (plus_twistsLettersU X R ex) ρ _ _ _ eD μ hc tw₁ tw₃ h₁ h₃ hl c⟩

set_option maxHeartbeats 4000000 in
/-- **Rule 3 at a pairing of a rotation of `D⁺`, at every paired expression** (Lemma 14.52): as
`plusDisc_rotate_rule3`, for every expression `eD` of the paired disc, in particular its expansion with readers replaced
by identities. -/
theorem plusRotate_rule3_any (Lw Rw Y : SymPlGH.Record.Direct.Word) {u : List (Fin (plusRD X R ex).letters)}
    (eD : Expr (plusRD X R ex).signature u (Lw.map (plusLo X R ex) ++
      (rotWord (plusRD X R ex) (plusLo X R ex) Y ++ Rw.map (plusLo X R ex)))) :
    ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
      (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (rotTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex)) (Rw.map (plusLo X R ex)) Y eD))
      (tw₁ tw₃ : TSel (𝐫𝐝)) (h₁ : TSel.letters tw₁ = Lw.map (plusLo X R ex))
      (h₃ : TSel.letters tw₃ = Rw.map (plusLo X R ex)),
      (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
        ((plusRD X R ex).toMirrors (rotTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex)) (Rw.map (plusLo X R ex)) Y eD)) ((plusRD X R ex).labelsToMirrors _ μ) →
      (∀ a ∈ Lw.map (plusLo X R ex) ++ (rotWord (plusRD X R ex) (plusLo X R ex) Y ++ Rw.map (plusLo X R ex)), ∀ l,
        (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l a)) →
      ∃ hg : TSel.letters (rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1)) = rotWord (plusRD X R ex) (plusLo X R ex) Y,
        stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
          ((plusRD X R ex).toMirrors (rotTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex)) (Rw.map (plusLo X R ex)) Y eD))
          ((plusRD X R ex).labelsToMirrors _ μ) (tw₁ ++ tw₃) (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
          capConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
            (Y.map (plusLo X R ex)).reverse
            ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1))
              (leftLift (𝐓𝐋𝐔).σ (rotWord (plusRD X R ex) (plusLo X R ex) Y)
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
            (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
              (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) •
          stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ ((plusRD X R ex).toMirrors eD)
            ((plusRD X R ex).labelsToMirrors eD μ.2.1) (tw₁ ++ ((rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1)) ++ tw₃))
            (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c ∧
        (stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
          ((plusRD X R ex).toMirrors (rotTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex)) (Rw.map (plusLo X R ex)) Y eD))
          ((plusRD X R ex).labelsToMirrors _ μ) (tw₁ ++ tw₃) (by rw [tsel_letters_append, h₁, h₃]; rfl) c ≠ 0 ↔
          capConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
            (Y.map (plusLo X R ex)).reverse
            ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1))
              (leftLift (𝐓𝐋𝐔).σ (rotWord (plusRD X R ex) (plusLo X R ex) Y)
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
            (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
              (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) ≠ 0 ∧
          stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ ((plusRD X R ex).toMirrors eD)
            ((plusRD X R ex).labelsToMirrors eD μ.2.1) (tw₁ ++ ((rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1)) ++ tw₃))
            (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c ≠ 0) ∧
        (LegsAgree (plusLoopCaps X R ex) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
            (Y.map (plusLo X R ex)).reverse
            ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1))
              (leftLift (𝐓𝐋𝐔).σ (rotWord (plusRD X R ex) (plusLo X R ex) Y)
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
            (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
              (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) →
          capConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
            (Y.map (plusLo X R ex)).reverse
            ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1))
              (leftLift (𝐓𝐋𝐔).σ (rotWord (plusRD X R ex) (plusLo X R ex) Y)
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
            (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
              (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) ≠ 0) :=
  fun ρ c μ tw₁ tw₃ h₁ h₃ hc hl =>
    stationRow_mirrors_rotate (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (plusLoopCaps X R ex) (fun _ => rfl)
      (fun _ => rfl) (plusMLs X R ex) (lemma_14_52_printed X R ex).1 (plusTwist_lawsAct X R ex)
      (plus_twistsLettersU X R ex) ρ _ _ _ eD μ hc tw₁ tw₃ h₁ h₃ hl c

end SymPlGH.Paper.Section14Record
