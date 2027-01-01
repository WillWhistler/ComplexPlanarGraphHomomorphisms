module

public import SymPlGH.Evaluation.Odd.Record.ReaderAt
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVPrime
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFlat

/-!
# The selecting readers fix the tree state (`P_U u = u`)

Lemma 15.24 (the cup state at the same selected word: the product
`P_U` of the piece projections fixes the tree state `u`), Lemma 15.17 (the
projection onto the piece at reader slot `i` is the reader `Θ_i`), Lemma 13.27
(`α_g Θ_i = Θ_{g(i)} α_g`), Theorem 15.20.

At every external output of a vertex of a tree state, with recorded reader slots `rs` (transported
by the labels of the coupons attached after them to their left, `treeVertices` with `slotAct`), the
reader of the last slot, the outermost one, fixes the term of the tree state
(`posReader_termX_flat`). The outermost reader is applied last at its letter and is idempotent, so
it fixes the term once applied; a later reader at another position commutes with it, a later
coupon to its right transports it by the coupon's label (`growOp_posReader_left`), a later coupon
to its left moves its position (`growOp_posReader_right`), and juxtaposition shifts positions.
Hence every selecting reader fixes the tree state (`treeReadFixed_flat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The slot action of the identity fixes every index. -/
theorem slotAct_one (a : Fin R.letters) (i : ℕ) : R.slotAct 1 a i = i := by
  unfold RecordDatum.slotAct
  split_ifs <;> simp

/-- **`ReadFixed` from the reader at the position.** -/
theorem readFixed_of_posReader {w : List (Fin R.letters)}
    (U : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (q i : ℕ)
    (h : R.posReader laws w q i * U = U) : R.ReadFixed laws U q i := by
  intro l a r hw hl hi
  subst hw hl
  rw [R.growOp_wordReader laws a r i hi l]
  exact h

/-- A selecting slot at a position comes from an external output at that position whose last
recorded slot it is. -/
theorem readSlot_some {vs : List (TreeVertex R.signature R.Perms)} {q i : ℕ}
    (h : R.readSlot vs q = some i) :
    ∃ x ∈ vs, ∃ (j : ℕ) (rs : List ℕ), x.outputs[j]? = some (some (q, rs)) ∧ rs.getLast? = some i := by
  unfold readSlot treeReaderAt at h
  cases hf : (vs.flatMap fun x => x.outputs.filterMap id).find? (fun y => y.1 = q) with
  | none =>
    rw [hf] at h
    simp at h
  | some y =>
    rw [hf] at h
    simp only [Option.map_some, Option.getD_some] at h
    have hy := List.mem_of_find?_eq_some hf
    have hyq := List.find?_some hf
    obtain ⟨x, hx, hy'⟩ := List.mem_flatMap.mp hy
    rw [List.mem_filterMap] at hy'
    obtain ⟨o, ho, hoy⟩ := hy'
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ho
    simp only [id] at hoy
    subst hoy
    simp only [decide_eq_true_eq] at hyq
    obtain ⟨q', rs⟩ := y
    simp only at hyq h
    subst hyq
    exact ⟨x, hx, j, rs, hj, h⟩

/-- A step through a cast map is a step through the map at some labels with the same top label. -/
theorem stepVertices_cast_top (vs : List (TreeVertex R.signature R.Perms)) (g : R.Perms)
    {l r u u' v : List (Fin R.letters)} (h : u = u') (X : Expr R.signature u v)
    (ℓ' : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' v)) (Expr.id r))) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)),
      stepVertices R.slotAct vs g
          (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' v)) (Expr.id r)) ℓ' =
        stepVertices R.slotAct vs g (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ ∧
      R.topLabel X ℓ.2.1.2.2 = R.topLabel (h ▸ X : Expr R.signature u' v) ℓ'.2.1.2.2 := by
  subst h
  exact ⟨ℓ', rfl, rfl⟩

/-- A step `growOp X` keeps a fixed point of a reader that passes it. -/
theorem fix_step {w w' : List (Fin R.letters)}
    {P : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × WordIdx R.letterDim w') L.K}
    {P₀ : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    {G : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × WordIdx R.letterDim w) L.K}
    {T : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K}
    (hc : G * P₀ = P * G) (hT : P₀ * T = T) : P * (G * T) = G * T := by
  rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, hT]

/-- **The outermost reader at an external output of a tree state without grows fixes its term**
(Lemmas 13.27, 15.17 and 15.24). -/
theorem posReader_termX_flat {w : List (Fin R.letters)} {t : Expr R.signature [] w}
    (ht : Bend.IsFlatTreeState t) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount t), ∀ x ∈ treeVertices R.slotAct t ℓ,
      ∀ (j p : ℕ) (rs : List ℕ) (i : ℕ), x.outputs[j]? = some (some (p, rs)) →
        rs.getLast? = some i → R.posReader laws w p i * R.termX laws t ℓ = R.termX laws t ℓ := by
  induction ht with
  | state k h =>
    intro ℓ x hx j p rs i hj hi
    obtain ⟨ℓ₀, he⟩ := treeVertices_cast R.slotAct h (Expr.coupon k) ℓ
    rw [he] at hx
    simp only [treeVertices, List.mem_singleton] at hx
    subst hx
    rw [outputs_freshVertex] at hj
    split_ifs at hj with hjm
    simp only [Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨-, rfl⟩ := hj
    simp at hi
  | @insert l r s k h hs ih =>
    intro ℓ x hx j p rs i hj hi
    obtain ⟨ℓB, he, htop⟩ := R.stepVertices_cast_top (treeVertices R.slotAct s ℓ.2.1) ℓ.1 h
      (Expr.coupon k) ℓ.2.2
    change x ∈ stepVertices R.slotAct (treeVertices R.slotAct s ℓ.2.1) ℓ.1 _ ℓ.2.2 at hx
    rw [he, stepVertices_insert R.slotAct _ _ k h] at hx
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨x₀, hx₀, rfl⟩ | rfl
    · -- the term
      have hT := R.atUnit_term_comp laws s _ ℓ
      rw [R.termX_step laws _ ℓ.2.2] at hT
      have htw := R.twisted_termX laws (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k)) ℓ.2.2.2.1.2.2
      have hrl := R.term_rightLin laws (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k)) ℓ.2.2.2.1.2.2
      change RightLin _ _ _ (R.termX laws (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k)) ℓ.2.2.2.1.2.2) at hrl
      rw [← htop] at htw
      set g := ℓB.2.1.2.2 with hg
      change R.Twisted laws g _ at htw
      -- the output
      rw [outputs_movePositions] at hj
      cases hq : x₀.outputs[j]? with
      | none => simp [TreeVertex.transportBefore, List.getElem?_mapIdx, hq] at hj
      | some o =>
        cases o with
        | none => simp [TreeVertex.transportBefore, List.getElem?_mapIdx, hq] at hj
        | some y =>
          obtain ⟨p₀, rs₀⟩ := y
          have hlet := treeVertices_letter_flat R.slotAct hs ℓ.2.1 x₀ hx₀ j p₀ rs₀ hq
          have hplt : p₀ < l.length + r.length := by
            have := (treeVertices_positions_flat R.slotAct hs ℓ.2.1).subset
              (mem_allPositions_of hx₀ hq)
            simp at this
            omega
          rw [hT]
          split_ifs with c1 c2
          · by_cases hpL : p₀ < l.length
            · -- a reader left of the coupon, transported by its label
              have ha : (R.signature.output x₀.coupon)[j]? = some l[p₀] := by
                rw [← hlet, List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_left hpL]
                simp [hpL]
              simp only [TreeVertex.transportBefore, List.getElem?_mapIdx, hq, ha, Option.map_some,
                hpL, ite_true, Option.some.injEq, Prod.mk.injEq] at hj
              obtain ⟨hp, rfl⟩ := hj
              have hp' : p = p₀ := by simpa [show ¬ l.length ≤ p₀ by omega] using hp.symm
              subst hp'
              rw [List.getLast?_map] at hi
              cases hl₀ : rs₀.getLast? with
              | none => simp [hl₀] at hi
              | some i₀ =>
                simp only [hl₀, Option.map_some, Option.some.injEq] at hi
                subst hi
                have hc := R.growOp_posReader_left laws r htw l p hpL i₀
                exact R.fix_step hc (ih ℓ.2.1 x₀ hx₀ j p rs₀ i₀ hq hl₀)
            · -- a reader right of the coupon, moved by the length of its output
              simp only [TreeVertex.transportBefore, List.getElem?_mapIdx, hq, Option.map_some,
                hpL, ite_false, Option.some.injEq, Prod.mk.injEq] at hj
              have hj' : (if l.length ≤ p₀ then p₀ + (R.signature.output k).length else p₀) = p ∧
                  rs₀ = rs := by
                revert hj
                cases (R.signature.output x₀.coupon)[j]? <;> simp
              obtain ⟨hp, rfl⟩ := hj'
              rw [ite_eq_left (show l.length ≤ p₀ by omega)] at hp
              subst hp
              obtain ⟨q', rfl⟩ : ∃ q', p₀ = l.length + ([] : List (Fin R.letters)).length + q' :=
                ⟨p₀ - l.length, by simp; omega⟩
              have hc := R.growOp_posReader_right laws r hrl l q' i
              have e : l.length + ([] : List (Fin R.letters)).length + q' +
                  (R.signature.output k).length = l.length + (R.signature.output k).length + q' := by
                simp; omega
              rw [e]
              exact R.fix_step hc (ih ℓ.2.1 x₀ hx₀ j _ rs₀ i hq hi)
          all_goals simp
    · rw [outputs_freshVertex] at hj
      split_ifs at hj with hjm
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨-, rfl⟩ := hj
      simp at hi
  | @read l r a s hs ih =>
    intro ℓ x hx j p rs i hj hi
    change x ∈ (treeVertices R.slotAct s ℓ.2.1).map
      (fun x => x.readAt l.length ℓ.2.2.2.1.2.2.2.val) at hx
    rw [List.mem_map] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    rw [outputs_readAt] at hj
    have hT := R.atUnit_term_comp laws s _ ℓ
    rw [R.termX_step laws _ ℓ.2.2, R.atUnit_term_read] at hT
    set ρ := ℓ.2.2.2.1.2.2 with hρ
    cases hq : x₀.outputs[j]? with
    | none => simp [hq] at hj
    | some o =>
      cases o with
      | none => simp [hq] at hj
      | some y =>
        obtain ⟨p₀, rs₀⟩ := y
        simp only [hq, Option.map_some, Option.some.injEq] at hj
        have hplt : p₀ < l.length + 1 + r.length := by
          have := (treeVertices_positions_flat R.slotAct hs ℓ.2.1).subset (mem_allPositions_of hx₀ hq)
          simp at this
          omega
        rw [hT]
        split_ifs with c1 c2 c3
        · have hΘ := R.growOp_wordReader laws a r ρ.2.val ρ.2.isLt l
          simp only [Fin.eta] at hΘ
          by_cases hpL : p₀ = l.length
          · simp only [hpL, ite_true, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            rw [List.getLast?_append, List.getLast?_singleton] at hi
            simp only [Option.some_or, Option.some.injEq] at hi
            subst hi
            rw [hΘ, ← Matrix.mul_assoc, R.posReader_idem]
          · simp only [hpL, ite_false, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            have hfix := ih ℓ.2.1 x₀ hx₀ j p₀ rs₀ i hq hi
            by_cases hlt : p₀ < l.length
            · have hc := R.growOp_posReader_left laws r (R.twisted_wordReader laws a ρ.2) l p₀ hlt i
              rw [R.slotAct_one] at hc
              exact R.fix_step hc hfix
            · obtain ⟨q', rfl⟩ : ∃ q', p₀ = l.length + [a].length + q' :=
                ⟨p₀ - l.length - 1, by simp; omega⟩
              have hc := R.growOp_posReader_right laws r (R.rightLin_wordReader laws a ρ.2) l q' i
              exact R.fix_step hc hfix
        all_goals first | simp | simp [R.growOp_zero]
  | @juxtapose w w' s s' hs hs' ih ih' =>
    intro ℓ x hx j p rs i hj hi
    change x ∈ treeVertices R.slotAct s ℓ.2.1 ++ (treeVertices R.slotAct s' ℓ.2.2).map (fun x =>
      x.movePositions fun q => q + w.length) at hx
    rw [R.atUnit_term_tensor laws]
    split_ifs with c
    · rw [List.mem_append, List.mem_map] at hx
      rcases hx with hx | ⟨x₀, hx₀, rfl⟩
      · have hplt : p < w.length := by
          have := (treeVertices_positions_flat R.slotAct hs ℓ.2.1).subset (mem_allPositions_of hx hj)
          simpa using this
        rw [R.posReader_append_left laws w w' p i hplt, Matrix.submatrix_mul_equiv,
          ← Matrix.mul_assoc, R.extendRight_mul, ih ℓ.2.1 x hx j p rs i hj hi]
      · rw [outputs_movePositions] at hj
        cases hq : x₀.outputs[j]? with
        | none => simp [hq] at hj
        | some o =>
          cases o with
          | none => simp [hq] at hj
          | some y =>
            obtain ⟨q, rs₀⟩ := y
            simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            have hrl := R.term_rightLin laws s ℓ.2.1
            change RightLin _ _ _ (R.termX laws s ℓ.2.1) at hrl
            rw [Nat.add_comm, R.posReader_append_right, Matrix.submatrix_mul_equiv,
              ← Matrix.mul_assoc,
              ← R.extendRight_loopMap_comm laws _ _ hrl (R.twisted_posReader laws w' q i)
                (R.slotComm_word laws 1 []) (R.slotComm_word laws 1 w),
              Matrix.mul_assoc, R.loopMap_mul, ih' ℓ.2.2 x₀ hx₀ j q rs₀ i hq hi]
    · simp

/-- **Every selecting reader fixes a tree state without grows** (Lemma 15.24: `P_U u = u`). -/
theorem treeReadFixed_flat {w : List (Fin R.letters)} {t : Expr R.signature [] w}
    (ht : Bend.IsFlatTreeState t) (ℓ : Expr.Labels R.Perms R.readerCount t) (q i : ℕ)
    (hs : R.readSlot (treeVertices R.slotAct t ℓ) q = some i) :
    R.ReadFixed laws (R.termX laws t ℓ) q i := by
  obtain ⟨x, hx, j, rs, hj, hi⟩ := R.readSlot_some hs
  exact R.readFixed_of_posReader laws _ q i (R.posReader_termX_flat laws ht ℓ x hx j q rs i hj hi)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
