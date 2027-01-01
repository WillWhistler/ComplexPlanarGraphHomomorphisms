module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLeafShape
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTree

/-!
# The strips of an island core (Section 14.10, Lemma 14.47; Lemma 14.37)

A leaf table of an island body with a strip label is the first leaf of an enlarged strip (`stripNodeC`): the strip
table from the enlarged leg to `Y [Aᵛ, Aᵛ, A] Yᵛ`, followed by the identities of `Y` and `Yᵛ` around the enlarged
child. The enlarged strip sits at a position of the island body (`PosAt`), and its target is a block of the target of
the island body (`TgtAt`): every node above a strip of an island body reads its target among the target of the body
(`islandBody_stripLeaf`, `islandCore_stripLeaf`). The letter `j` of the word `Y` of the target of the strip table is
joined by the band of the strip to the letter `j` of the identity of `Y` (`stripNodeC_band`), which is the letter
`j` of the block of the target of the strip in the target of the island core.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Subterms whose target is a block of the target -/

section Tgt

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **A subterm whose target is a block of the target of an expression**: the number of its first leaf and the place
of its first target letter in the target of the expression. -/
inductive TgtAt (c : CExpr S) : CExpr S → ℕ → ℕ → Prop
  | refl : TgtAt c c 0 0
  | compR {f g : CExpr S} {o p : ℕ} : TgtAt c (.comp f g) o p → TgtAt c g (o + leafCount f) p
  | tens_l {f g : CExpr S} {o p : ℕ} : TgtAt c (.tensor f g) o p → TgtAt c f o p
  | tens_r {f g : CExpr S} {o p : ℕ} : TgtAt c (.tensor f g) o p →
      TgtAt c g (o + leafCount f) (p + (runTgt ws f 0).length)

variable {ws}

theorem length_runTgt_shift (f : CExpr S) (o o' : ℕ) : (runTgt ws f o).length = (runTgt ws f o').length := by
  induction f generalizing o o' with
  | comp f g _ ihg => exact ihg _ _
  | tensor f g ihf ihg => simp only [runTgt, List.length_append, ihf o o', ihg (o + leafCount f) (o' + leafCount f)]
  | _ => simp [runTgt, lettersAt]

/-- **The target of a subterm at a block is read there in the target of the expression.** -/
theorem runTgt_tgtAt {c d : CExpr S} {o p : ℕ} (h : TgtAt ws c d o p) (o₁ : ℕ) :
    ∀ (q : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws d (o₁ + o))[q]? = some x → (runTgt ws c o₁)[p + q]? = some x := by
  induction h with
  | refl => intro q x hx; simpa using hx
  | @compR f g o p _ ih =>
      intro q x hx
      exact ih q x (by simp only [runTgt]; rwa [Nat.add_assoc])
  | @tens_l f g o p _ ih =>
      intro q x hx
      exact ih q x (by simp only [runTgt]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
  | @tens_r f g o p _ ih =>
      intro q x hx
      have hl : (runTgt ws f (o₁ + o)).length = (runTgt ws f 0).length := length_runTgt_shift f _ _
      have := ih ((runTgt ws f 0).length + q) x (by
        simp only [runTgt]
        rw [List.getElem?_append_right (by omega), show (runTgt ws f 0).length + q - (runTgt ws f (o₁ + o)).length = q
          by omega]
        rwa [← Nat.add_assoc] at hx)
      rwa [Nat.add_assoc]

theorem TgtAt.trans {c d : CExpr S} {o p : ℕ} (hd : TgtAt ws c d o p) {e : CExpr S} {o' p' : ℕ}
    (he : TgtAt ws d e o' p') : TgtAt ws c e (o + o') (p + p') := by
  induction he with
  | refl => simpa using hd
  | @compR f g o₁ p₁ _ ih => rw [show o + (o₁ + leafCount f) = o + o₁ + leafCount f by omega]; exact .compR ih
  | tens_l _ ih => exact .tens_l ih
  | @tens_r f g o₁ p₁ _ ih =>
      rw [show o + (o₁ + leafCount f) = o + o₁ + leafCount f by omega,
        show p + (p₁ + (runTgt ws f 0).length) = p + p₁ + (runTgt ws f 0).length by omega]
      exact .tens_r ih

end Tgt

/-! ## The enlarged strips of an island body -/

section Core

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S) (stripL : ℕ → Bool)

/-- **A strip of a tree at the index of its written words**: the strip on `Y` around the child `c'` at the index `k'`
of the tree whose written words start at `k`. -/
inductive StripIn : GTree → ℕ → ℕ → Word → GTree → Prop
  | here (Y : Word) (c : GTree) (k : ℕ) : StripIn (.strip Y c) k k Y c
  | prodL {a b : GTree} {k k' : ℕ} {Y : Word} {c : GTree} : StripIn a k k' Y c → StripIn (.prod a b) k k' Y c
  | prodR {a b : GTree} {k k' : ℕ} {Y : Word} {c : GTree} :
      StripIn b (k + a.islandWords) k' Y c → StripIn (.prod a b) k k' Y c
  | inner {Y₀ : Word} {c₀ : GTree} {k k' : ℕ} {Y : Word} {c : GTree} :
      StripIn c₀ (k + 3) k' Y c → StripIn (.strip Y₀ c₀) k k' Y c

/-- **A leaf table of an island body with a strip label is the strip table of an enlarged strip** at a position whose
target is a block of the target of the body. -/
theorem islandBody_stripLeaf (hDp : stripL I.labDp = false) (hDl : ∀ Z, stripL (I.labDl Z) = false) (ws : WordProgram) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → ∀ (o₁ : ℕ) {o l : ℕ} {s t : ℕ × Bool},
      (o, CExpr.table l s t) ∈ leavesFrom e o₁ → stripL l = true →
        ∃ (Y : Word) (k' : ℕ) (c : GTree) (ec : CExpr S) (o₀ i₀ vb₀ p : ℕ), l = I.labSl Y ∧
          PosAt e (stripNodeC I Y k' ec) o₀ i₀ vb₀ ∧ TgtAt ws e (stripNodeC I Y k' ec) o₀ p ∧
          o = o₁ + o₀ ∧ s = I.leg ∧ t = I.wp (k' + 2) ∧ StripIn g k k' Y c ∧ islandBody I c (k' + 3) = some ec
  | .unit, _, _, h, _, _, _, _, _, _, _ => by simp [islandBody] at h
  | .prod a b, k, e, h, o₁, o, l, s, t, he, hl => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; cases h
          | some eb =>
              rw [ha, hb] at h
              cases h
              obtain ⟨Y, k', c, ec, o₀, i₀, vb₀, p, h1, hp, ht, h3, h4, h5, h6, h7⟩ :=
                islandBody_stripLeaf hDp hDl ws b _ _ hb o₁ he hl
              exact ⟨Y, k', c, ec, o₀, i₀, vb₀, p, h1, hp, ht, h3, h4, h5, .prodR h6, h7⟩
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              obtain ⟨Y, k', c, ec, o₀, i₀, vb₀, p, h1, hp, ht, h3, h4, h5, h6, h7⟩ :=
                islandBody_stripLeaf hDp hDl ws a _ _ ha o₁ he hl
              exact ⟨Y, k', c, ec, o₀, i₀, vb₀, p, h1, hp, ht, h3, h4, h5, .prodL h6, h7⟩
          | some eb =>
              rw [ha, hb] at h
              cases h
              simp only [leavesFrom, List.mem_append, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq,
                leafCount] at he
              rcases he with ⟨-, rfl, -, -⟩ | he | he
              · rw [hDp] at hl; cases hl
              · obtain ⟨Y, k', c, ec, o₀, i₀, vb₀, p, h1, hp, ht, h3, h4, h5, h6, h7⟩ :=
                  islandBody_stripLeaf hDp hDl ws a _ _ ha _ he hl
                refine ⟨Y, k', c, ec, 1 + o₀, 1 + i₀, 0 + vb₀, 0 + p, h1, ?_, ?_, by omega, h4, h5, .prodL h6, h7⟩
                · exact PosAt.trans (PosAt.tens_l (PosAt.compR (c := CExpr.comp (.table I.labDp I.leg I.leg2)
                    (.tensor ea eb)) .refl)) hp
                · have := TgtAt.trans (TgtAt.tens_l (TgtAt.compR (c := CExpr.comp (.table I.labDp I.leg I.leg2)
                    (.tensor ea eb)) (ws := ws) .refl)) ht
                  simpa [leafCount] using this
              · obtain ⟨Y, k', c, ec, o₀, i₀, vb₀, p, h1, hp, ht, h3, h4, h5, h6, h7⟩ :=
                  islandBody_stripLeaf hDp hDl ws b _ _ hb _ he hl
                refine ⟨Y, k', c, ec, 1 + leafCount ea + o₀, 1 + nComp ea + i₀, nVars ea + vb₀,
                  (runTgt ws ea 0).length + p, h1, ?_, ?_, by omega, h4, h5, .prodR h6, h7⟩
                · have := PosAt.trans (PosAt.tens_r (PosAt.compR (c := CExpr.comp (.table I.labDp I.leg I.leg2)
                    (.tensor ea eb)) .refl)) hp
                  simpa [leafCount, nComp, nVars, CExpr.varKinds, Nat.add_assoc] using this
                · have := TgtAt.trans (TgtAt.tens_r (TgtAt.compR (c := CExpr.comp (.table I.labDp I.leg I.leg2)
                    (.tensor ea eb)) (ws := ws) .refl)) ht
                  simpa [leafCount, Nat.add_assoc] using this
  | .strip Y₀ c₀, k, e, h, o₁, o, l, s, t, he, hl => by
      unfold islandBody at h
      cases hc : islandBody I c₀ (k + 3) with
      | none => rw [hc] at h; cases h
      | some ec =>
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [leavesFrom, List.mem_append, List.mem_singleton, Prod.mk.injEq, leafCount] at he
          rcases he with ⟨h0, h0'⟩ | h0 | he | h0
          · cases h0'
            refine ⟨Y₀, k, c₀, ec, 0, 0, 0, 0, rfl, .refl, .refl, by omega, rfl, rfl, .here Y₀ c₀ k, hc⟩
          · cases h0.2
          · obtain ⟨Y, k', c, ec', o₀, i₀, vb₀, p, h1, hp, ht, h3, h4, h5, h6, h7⟩ :=
              islandBody_stripLeaf hDp hDl ws c₀ _ _ hc _ he hl
            refine ⟨Y, k', c, ec', 2 + o₀, 1 + i₀, 0 + vb₀, (portWordAt ws (I.wp k)).length + p, h1, ?_, ?_,
              by omega, h4, h5, .inner h6, h7⟩
            · have := PosAt.trans (PosAt.tens_l (PosAt.tens_r (PosAt.compR (c := stripNodeC I Y₀ k ec) .refl))) hp
              simpa [stripNodeC, leafCount, nComp, nVars, CExpr.varKinds, Nat.add_assoc] using this
            · have := TgtAt.trans (TgtAt.tens_l (TgtAt.tens_r (TgtAt.compR (c := stripNodeC I Y₀ k ec) (ws := ws)
                .refl))) ht
              simpa [stripNodeC, leafCount, runTgt, lettersAt, Nat.add_assoc] using this
          · cases h0.2
  | .dec l' Zw, k, e, h, o₁, o, l, s, t, he, hl => by
      unfold islandBody at h
      cases hd : I.dec l' with
      | none => rw [hd] at h; cases h
      | some kd =>
          have hD := islandBody_dec I l' k Zw hd
          rw [islandBody, h] at hD
          cases hD
          simp [decoderLeafC, decoderExpr, leavesFrom, leafCount] at he
          obtain ⟨-, rfl, -, -⟩ := he
          rw [hDl] at hl; cases hl

/-- **A leaf table of an island core with a strip label is the strip table of an enlarged strip** at a position whose
target is a block of the target of the core. -/
theorem islandCore_stripLeaf (hDp : stripL I.labDp = false) (hDl : ∀ Z, stripL (I.labDl Z) = false)
    (hCl : stripL I.labCl = false) (hCu : stripL I.labCu = false) (ws : WordProgram) {pN : ℕ × Bool} {g : GTree}
    {J : CExpr S} (h : islandCore I pN g = some J) (o₁ : ℕ) {o l : ℕ} {s t : ℕ × Bool}
    (he : (o, CExpr.table l s t) ∈ leavesFrom J o₁) (hl : stripL l = true) :
    ∃ (Y : Word) (k' : ℕ) (c : GTree) (ec : CExpr S) (o₀ i₀ vb₀ p : ℕ), l = I.labSl Y ∧
      PosAt J (stripNodeC I Y k' ec) o₀ i₀ vb₀ ∧ TgtAt ws J (stripNodeC I Y k' ec) o₀ p ∧
      o = o₁ + o₀ ∧ s = I.leg ∧ t = I.wp (k' + 2) ∧ StripIn g 0 k' Y c ∧ islandBody I c (k' + 3) = some ec := by
  unfold islandCore at h
  cases hb : islandBody I g 0 with
  | none => rw [hb] at h; cases h
  | some e =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [leavesFrom, List.mem_append, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq, leafCount] at he
      rcases he with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩ | he
      · rw [hCl] at hl; cases hl
      · rw [hCu] at hl; cases hl
      · obtain ⟨Y, k', c, ec, o₀, i₀, vb₀, p, h1, hp, ht, h3, h4, h5, h6, h7⟩ :=
          islandBody_stripLeaf I stripL hDp hDl ws g 0 e hb _ he hl
        refine ⟨Y, k', c, ec, 2 + o₀, 2 + i₀, 0 + vb₀, 0 + p, h1, ?_, ?_, by omega, h4, h5, h6, h7⟩
        · have := PosAt.trans (PosAt.compR (PosAt.compR (c := CExpr.comp (.table I.labCl pN I.root)
            (.comp (.table I.labCu I.root I.leg) e)) .refl)) hp
          simpa [leafCount, nComp, nVars, CExpr.varKinds, Nat.add_assoc] using this
        · have := TgtAt.trans (TgtAt.compR (TgtAt.compR (c := CExpr.comp (.table I.labCl pN I.root)
            (.comp (.table I.labCu I.root I.leg) e)) (ws := ws) .refl)) ht
          simpa [leafCount, Nat.add_assoc] using this

end Core

/-! ## The band of a strip -/

section Band

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram) (I : IslandPorts R₀.signature)

/-- **The letter `j` of the word of the target of the strip table is joined to the letter `j` of the identity of `Y`**
by the band of the enlarged strip, at a position of an expression. -/
theorem stripNodeC_band {c : CExpr R₀.signature} {Y : Word} {k : ℕ} {e : CExpr R₀.signature} {o₀ i₀ vb₀ : ℕ}
    (hpos : PosAt c (stripNodeC I Y k e) o₀ i₀ vb₀) {j : ℕ} (hj : j < (portWordAt ws (I.wp k)).length)
    (hj2 : j < (portWordAt ws (I.wp (k + 2))).length) :
    ((o₀ + 1, j), i₀, j, true) ∈ bandNbrs ws c 0 0 (o₀, (portWordAt ws I.leg).length + j) ∧
      ((o₀, (portWordAt ws I.leg).length + j), i₀, j, false) ∈ bandNbrs ws c 0 0 (o₀ + 1, j) := by
  have hc0 : (compPairs ws (stripNodeC I Y k e) o₀)[0]? = some
      ((runTgt ws (CExpr.table (S := R₀.signature) (I.labSl Y) I.leg (I.wp (k + 2))) o₀).map Prod.fst,
        (runSrc ws (CExpr.tensor (.identity (I.wp k)) (.tensor e (.identity (I.wp (k + 1))))) (o₀ + 1)).map
          Prod.fst) := by
    simp [stripNodeC, compPairs, leafCount]
  have hT : ((runTgt ws (CExpr.table (S := R₀.signature) (I.labSl Y) I.leg (I.wp (k + 2))) o₀).map Prod.fst)[j]? =
      some (o₀, (portWordAt ws I.leg).length + j) := by
    simp [runTgt, hj2]
  have hS : ((runSrc ws (CExpr.tensor (.identity (I.wp k)) (.tensor e (.identity (I.wp (k + 1))))) (o₀ + 1)).map
      Prod.fst)[j]? = some (o₀ + 1, j) := by
    simp only [runSrc, List.map_append]
    rw [List.getElem?_append_left (by simp [lettersAt, hj])]
    simp [lettersAt, hj]
  have := bandNbrs_complete ws c 0 0 (i₀ + 0) _ _ (compPairs_posAt hpos 0 _ hc0) j _ _ hT hS
  simpa using this

end Band

end SymPlGH.Paper.Section14Record
