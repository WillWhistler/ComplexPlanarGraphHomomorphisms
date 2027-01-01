module

public import SymPlGH.Paper.Section14PlusDiscLetterMapApartNodes
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupWidths
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupBounds
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupApart

/-!
# The entries of a node are apart in the leaves of its expansion (Section 14.10, Lemma 14.47)

The letter entries of a node whose expansion stands at the leaf `o` of `D⁺` are apart in the interval of leaves of its
expansion (`Record.letterEs'_apart`): the parts of the node stand at their own leaves, its children at the leaves of
their places in its expansion, the children below the two arms of a composite or a tensor product at disjoint
intervals. The nodes read by `ext` (the maps of rotated forms, rotations, closings and detached trees) are apart by
hypothesis (`ExtApart`). At the root this is the premise of `letterMapD'_eq_of_apart` (`Record.letterEs'_root_apart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

/-- The three lists of entries of a node apart in an interval. -/
def Inv3 (extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop) (E : List LetterEntry × List LetterEntry × List LetterEntry)
    (lo len : ℕ) : Prop :=
  InvL extCov E.1 lo len ∧ InvL extCov E.2.1 lo len ∧ InvL extCov E.2.2 lo len

/-- The leaves of an expression read by a partial map are at most its leaves. -/
theorem filterMap_leaves_le {n : ℕ} {S : CouponSignature n} (c : CExpr S) (o : ℕ) (f : ℕ × CExpr S → Option ℕ) :
    ((leavesFrom c o).filterMap f).length ≤ leafCount c := by
  have h := congrArg List.length (leavesFrom_fst c o)
  simp only [List.length_map, List.length_range'] at h
  rw [← h]
  exact List.length_filterMap_le _ _

/-- The identities of ports have a leaf for each port. -/
theorem length_le_leafCount_idPorts {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ ps : List (ℕ × Bool), ps.length ≤ leafCount (Cat.idPorts ws ps)
  | [] => by simp
  | [_] => by simp [PlusCatalogue.idPorts, leafCount]
  | _ :: q :: qs => by
      have := length_le_leafCount_idPorts Cat ws (q :: qs)
      simp only [PlusCatalogue.idPorts, leafCount, List.length_cons] at this ⊢
      omega

/-- An entry in the interval of one leaf. -/
theorem InvL.single {e : LetterEntry} {lo len : ℕ} (he : ∀ x, entryCovers extCov e x → lo ≤ x.1 ∧ x.1 < lo + len) :
    InvL extCov [e] lo len :=
  ⟨List.pairwise_singleton _ _, fun e' he' x hx => by rw [List.mem_singleton.mp he'] at hx; exact he x hx⟩

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop)

set_option quotPrecheck false
set_option hygiene false

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- The nodes whose letter entries `ext` gives: the maps of rotated forms, rotations, closings and detached trees. -/
def IsExtLetterNode : ENode → Prop
  | .rotate _ _ => True
  | .close _ _ _ => True
  | .detached _ _ => True
  | .rotMap _ _ _ _ => True
  | _ => False

/-- **The entries of `ext` are apart in the leaves of the expansion of their node**, when those of the children are
apart in the leaves of their places. -/
def ExtApart (ext : ExtLetterEs) : Prop :=
  ∀ (i o : ℕ) (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
    (hi : i < r.exprs.length), IsExtLetterNode r.exprs[i] → (r.plusAt Cat (rleg) K i).isSome →
    (∀ a p, WrapChild r.exprs[i] a p →
      Inv3 extCov (sub a p) (Record.childOff Cat K r i p o) (leafCount (Record.xAt Cat K r a))) →
    InvL extCov (ext i o sub).1 o (leafCount (Record.xAt Cat K r i)) ∧
      InvL extCov (ext i o sub).2 o (leafCount (Record.xAt Cat K r i))

/-- **An entry apart from every entry of a list apart in an interval**, covering letters in the interval. -/
theorem InvL.cons' {e : LetterEntry} {L : List LetterEntry} {lo len : ℕ} (hL : InvL extCov L lo len)
    (he : ∀ x, entryCovers extCov e x → lo ≤ x.1 ∧ x.1 < lo + len) (hap : ∀ b ∈ L, CoverApart extCov e b) :
    InvL extCov (e :: L) lo len := by
  refine ⟨List.pairwise_cons.mpr ⟨hap, hL.1⟩, fun b hb x hx => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact he x hx
  · exact hL.2 b hb x hx

/-- The letters before a block and in it come before the letters of a later block. -/
theorem sum_take_add_getD_le (bs : List Word) {j j' : ℕ} (h : j < j') :
    ((bs.take j).map List.length).sum + (bs.getD j []).length ≤ ((bs.take j').map List.length).sum := by
  induction bs generalizing j j' with
  | nil => simp
  | cons b bs ih =>
      cases j' with
      | zero => omega
      | succ j' =>
          cases j with
          | zero => simp
          | succ j => simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ]
                      have := ih (Nat.lt_of_succ_lt_succ h); omega

theorem xAt_of_plusAt {i : ℕ} {c : CExpr P.R.signature} (h : r.plusAt Cat (rleg) K i = some c) :
    Record.xAt Cat K r i = c := by
  simp [Record.xAt, h]

theorem letterEs'_apart (ext : ExtLetterEs) (hext : ExtApart Cat K r extCov ext)
    (hbend : ∀ i o a k (hi : i < r.exprs.length), r.exprs[i] = .bend a k → (r.plusAt Cat (rleg) K i).isSome →
      (∀ o', Inv3 extCov (Record.letterEs' Cat K r leg cands ext a o') o' (leafCount (Record.xAt Cat K r a))) →
      Inv3 extCov (Record.letterEs' Cat K r leg cands ext i o) o (leafCount (Record.xAt Cat K r i))) :
    ∀ i o, i < r.exprs.length → (r.plusAt Cat (rleg) K i).isSome →
      Inv3 extCov (Record.letterEs' Cat K r leg cands ext i o) o (leafCount (Record.xAt Cat K r i)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o hi hs
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  have hxc := xAt_of_plusAt Cat K r hc
  have hpe := plusAt_eq Cat (rleg) K r i hi
  rw [hc] at hpe
  rw [Record.letterEs', dif_pos hi]
  split
  next t s g heq =>
    rw [hxc]
    refine ⟨InvL.single fun x hx => ?_, InvL.single fun x hx => ?_, InvL.single fun x hx => ?_⟩ <;>
      exact covers_loc hx
  next t s g heq =>
    rw [hxc]
    refine ⟨InvL.single fun x hx => ?_, InvL.single fun x hx => ?_, InvL.single fun x hx => ?_⟩ <;>
      exact covers_loc hx
  next p heq =>
    have hpos := leafCount_pos (Record.xAt Cat K r i)
    refine ⟨(InvL.single fun x hx => covers_cup hx).mono le_rfl (by omega),
      (InvL.single fun x hx => covers_cup hx).mono le_rfl (by omega),
      (InvL.single fun x hx => covers_cup hx).mono le_rfl (by omega)⟩
  next p heq =>
    have hpos := leafCount_pos (Record.xAt Cat K r i)
    refine ⟨InvL.nil _ _, (InvL.single fun x hx => covers_idents hx).mono le_rfl (by simp; omega),
      (InvL.single fun x hx => covers_idents hx).mono le_rfl (by simp; omega)⟩
  next a b heq =>
    rw [heq] at hpe
    replace hpe := hpe.symm
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpe
    obtain ⟨x, hx, y, hy, hxy⟩ := hpe
    have ha : a < i := by by_contra h; rw [if_neg h] at hx; cases hx
    have hb : b < i := by by_contra h; rw [if_neg h] at hy; cases hy
    rw [if_pos ha] at hx
    rw [if_pos hb] at hy
    subst hxy
    have IA := ih a ha o (by omega) (by rw [hx]; rfl)
    have IB := ih b hb (o + leafCount x) (by omega) (by rw [hy]; rfl)
    rw [xAt_of_plusAt Cat K r hx] at IA
    rw [xAt_of_plusAt Cat K r hy] at IB
    have h1 : Record.childOff Cat K r i [Step.tens_l] o = o := by
      simp only [Record.childOff, hxc, compressedBase]
    have h2 : Record.childOff Cat K r i [Step.tens_r] o = o + leafCount x := by
      simp only [Record.childOff, hxc, compressedBase]
    simp only [dif_pos ha, dif_pos hb, h1, h2]
    rw [hxc]
    refine ⟨?_, ?_, InvL.nil _ _⟩
    · exact InvL.append (IA.1.prefL _) (IB.1.prefL _) (Or.inl le_rfl) ⟨le_rfl, by simp [leafCount]⟩
        ⟨by omega, by simp [leafCount]; omega⟩
    · exact InvL.append IA.2.1 (IB.2.1.prefL _) (Or.inl le_rfl) ⟨le_rfl, by simp [leafCount]⟩
        ⟨by omega, by simp [leafCount]; omega⟩
  next a b heq =>
    rw [heq] at hpe
    replace hpe := hpe.symm
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpe
    obtain ⟨x, hx, y, hy, hxy⟩ := hpe
    have ha : a < i := by by_contra h; rw [if_neg h] at hx; cases hx
    have hb : b < i := by by_contra h; rw [if_neg h] at hy; cases hy
    rw [if_pos ha] at hx
    rw [if_pos hb] at hy
    subst hxy
    have IA := ih a ha o (by omega) (by rw [hx]; rfl)
    have IB := ih b hb (o + leafCount x) (by omega) (by rw [hy]; rfl)
    rw [xAt_of_plusAt Cat K r hx] at IA
    rw [xAt_of_plusAt Cat K r hy] at IB
    have h1 : Record.childOff Cat K r i [Step.tens_l] o = o := by
      simp only [Record.childOff, hxc, compressedBase]
    have h2 : Record.childOff Cat K r i [Step.tens_r] o = o + leafCount x := by
      simp only [Record.childOff, hxc, compressedBase]
    simp only [dif_pos ha, dif_pos hb, h1, h2]
    rw [hxc]
    refine ⟨?_, ?_, ?_⟩
    · exact InvL.append (IA.1.prefL _) (IB.1.prefL _) (Or.inl le_rfl) ⟨le_rfl, by simp [leafCount]⟩
        ⟨by omega, by simp [leafCount]; omega⟩
    · exact InvL.append IA.2.1 (IB.2.1.prefL _) (Or.inl le_rfl) ⟨le_rfl, by simp [leafCount]⟩
        ⟨by omega, by simp [leafCount]; omega⟩
    · exact InvL.append (IA.2.2.innerL _) (IB.2.2.innerL _) (Or.inl le_rfl) ⟨le_rfl, by simp [leafCount]⟩
        ⟨by omega, by simp [leafCount]; omega⟩
  next p a n heq =>
    rw [heq] at hpe
    replace hpe := hpe.symm
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpe
    obtain ⟨x, hx, la, hla, cc, hcc, hxy⟩ := hpe
    have ha : a < i := by by_contra h; rw [if_neg h] at hx; cases hx
    rw [if_pos ha] at hx
    subst hxy
    have hsplit : ((r.exprLegs K a).bind fun la => splitItems r.program n la.2) = some cc := by
      rw [hla]; exact hcc
    set L1 := leafCount (Cat.idPorts r.program (Cat.ports r.program cc.1))
    set L3 := leafCount (Cat.idPorts r.program (Cat.ports r.program cc.2))
    have hc1 : Record.childOff Cat K r i [Step.compL] o = o := by
      simp only [Record.childOff, hxc, compressedBase]
    have hc2 : Record.childOff Cat K r i [Step.compR, Step.tens_l] o = o + leafCount x := by
      simp only [Record.childOff, hxc, compressedBase]
    have hc3 : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o = o + leafCount x + L1 := by
      simp only [Record.childOff, hxc, compressedBase]; rfl
    have hc4 : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o = o + leafCount x + L1 + 1 := by
      simp only [Record.childOff, hxc, compressedBase, leafCount]; rfl
    have hL : leafCount (Record.xAt Cat K r i) = leafCount x + L1 + 1 + L3 := by
      rw [hxc]; simp only [leafCount]; omega
    have hp1 := length_le_leafCount_idPorts Cat r.program (Cat.ports r.program cc.1)
    have hp3 := length_le_leafCount_idPorts Cat r.program (Cat.ports r.program cc.2)
    have hpos := leafCount_pos x
    have IA := ih a ha o (by omega) (by rw [hx]; rfl)
    rw [xAt_of_plusAt Cat K r hx] at IA
    simp only [hsplit, hc1, hc2, hc3, hc4, dif_pos ha]
    have hI1 : ∀ z, entryCovers extCov (partL [] (o + leafCount x)
        (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program cc.1)) 0 0 none)) z →
        o + leafCount x ≤ z.1 ∧ z.1 < o + leafCount x + L1 := by
      intro z hz; have := covers_front hz; simp only [portLens, List.length_map] at this; omega
    have hI3 : ∀ z, entryCovers extCov (partL [] (o + leafCount x + L1 + 1)
        (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program cc.2))
          ((discLetters Cat r.program cc.1).length + 2 * (Cat.flatW (r.program.word p)).length) 0 none)) z →
        o + leafCount x + L1 + 1 ≤ z.1 ∧ z.1 < o + leafCount x + L1 + 1 + L3 := by
      intro z hz; have := covers_front hz; simp only [portLens, List.length_map] at this; omega
    have hk : ∀ j x', keyCovers extCov (([] : List Step), o + leafCount x + L1,
        LetterPart.cup ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j []).length
          (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum) x' →
        x'.1 = o + leafCount x + L1 ∧
          (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum ≤ x'.2 ∧
          x'.2 < (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum +
            ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j []).length := fun j x' h => h
    have HD : ∀ da : Disc Letter (Section14Composite.Piece P), InvL extCov
        (partL [] (o + leafCount x)
            (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program cc.1)) 0 0 none) ::
          partL [] (o + leafCount x + L1 + 1)
            (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program cc.2))
              ((discLetters Cat r.program cc.1).length + 2 * (Cat.flatW (r.program.word p)).length) 0 none) ::
          insCupsEL (plusKinds Cat r.program) isDiscL splitAtL cutAtL da (discLetters Cat r.program cc.1).length
            (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
            (fun j => ([], o + leafCount x + L1,
              .cup ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j []).length
                (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum))
            (Record.letterEs' Cat K r leg cands ext a o).1) o (leafCount (Record.xAt Cat K r i)) := by
      intro da
      have hkf : ∀ j j', j < j' → ∀ x', ¬ (keyCovers extCov (([] : List Step), o + leafCount x + L1,
          LetterPart.cup ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j []).length
            (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum) x' ∧
          keyCovers extCov (([] : List Step), o + leafCount x + L1,
          LetterPart.cup ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j' []).length
            (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j').map List.length).sum) x') := by
        intro j j' hjj x' ⟨h1, h2⟩
        have := hk j x' h1; have := hk j' x' h2
        have := sum_take_add_getD_le (cupBlocks Cat r.program p (Record.gapPlan Cat K r)) hjj
        omega
      have hs : ∀ j x', keyCovers extCov (([] : List Step), o + leafCount x + L1,
          LetterPart.cup ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j []).length
            (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum) x' →
          ¬ (o ≤ x'.1 ∧ x'.1 < o + leafCount x) := fun j x' h h' => by have := hk j x' h; omega
      have haux := insCupsEL_aux (plusKinds Cat r.program) _ hkf hs
        (cupBlocks Cat r.program p (Record.gapPlan Cat K r)) da (discLetters Cat r.program cc.1).length 0
        _ IA.1.1 (fun e he => Or.inl (IA.1.2 e he))
      simp only [Nat.zero_add] at haux
      have hin : ∀ e ∈ insCupsEL (plusKinds Cat r.program) isDiscL splitAtL cutAtL da
          (discLetters Cat r.program cc.1).length (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
          (fun j => ([], o + leafCount x + L1,
            .cup ((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).getD j []).length
              (((cupBlocks Cat r.program p (Record.gapPlan Cat K r)).take j).map List.length).sum))
          (Record.letterEs' Cat K r leg cands ext a o).1, ∀ x', entryCovers extCov e x' →
            (o ≤ x'.1 ∧ x'.1 < o + leafCount x) ∨ x'.1 = o + leafCount x + L1 := by
        intro e he x' hx'
        rcases haux.2 e he with hold | ⟨j, -, hj⟩
        · exact Or.inl (hold x' hx')
        · exact Or.inr (hk j x' (hj x' hx')).1
      have H3 : InvL extCov _ o (leafCount (Record.xAt Cat K r i)) :=
        ⟨haux.1, fun e he x' hx' => by rcases hin e he x' hx' with h | h <;> omega⟩
      refine InvL.cons' extCov (InvL.cons' extCov H3 (fun z hz => by have := hI3 z hz; omega) ?_)
        (fun z hz => by have := hI1 z hz; omega) ?_
      · intro b hb z ⟨h1, h2⟩
        have := hI3 z h1; rcases hin b hb z h2 with h | h <;> omega
      · intro b hb z ⟨h1, h2⟩
        have := hI1 z h1
        rcases List.mem_cons.mp hb with rfl | hb
        · have := hI3 z h2; omega
        · rcases hin b hb z h2 with h | h <;> omega
    have HP : ∀ w : Word, InvL extCov
        [partL [Step.tens_l] o (.idents [w.length] 0 (some (discLetters Cat r.program cc.1).length)),
          partL [Step.tens_r, Step.tens_r] o (.idents [w.length] (discLetters Cat r.program cc.1).length none),
          partL [Step.tens_l] (o + leafCount x)
            (.idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program cc.1)) 0 none),
          partL [Step.tens_r, Step.tens_l] (o + leafCount x + L1) (.cup (Cat.flatW (r.program.word p)).length 0),
          partL [Step.tens_r, Step.tens_r] (o + leafCount x + L1 + 1)
            (.idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program cc.2)) 0 none)]
        o (leafCount (Record.xAt Cat K r i)) := by
      intro w
      have H5 := InvL.single (extCov := extCov) (e := partL [Step.tens_r, Step.tens_r] (o + leafCount x + L1 + 1)
        (.idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program cc.2)) 0 none))
        (lo := o + leafCount x + L1 + 1) (len := L3)
        (fun z hz => by have := covers_idents hz; simp only [portLens, List.length_map] at this; omega)
      have H4 := InvL.cons (e := partL [Step.tens_r, Step.tens_l] (o + leafCount x + L1)
          (.cup (Cat.flatW (r.program.word p)).length 0)) (fun z hz => covers_cup hz) H5 (Or.inl le_rfl) (lo := o + leafCount x + L1) (len := 1 + L3)
        ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
      have H3 := InvL.cons (e := partL [Step.tens_l] (o + leafCount x)
            (.idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program cc.1)) 0 none))
          (lo₁ := o + leafCount x) (n₁ := L1) (fun z hz => by
          have := covers_idents hz; simp only [portLens, List.length_map] at this; omega) H4 (Or.inl le_rfl)
        (lo := o + leafCount x) (len := L1 + 1 + L3) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
      have H2 := InvL.cons (e := partL [Step.tens_r, Step.tens_r] o
            (.idents [w.length] (discLetters Cat r.program cc.1).length none)) (lo₁ := o) (n₁ := 1) (fun z hz => by have := covers_idents hz; simpa using this) H3
        (Or.inl (by omega)) (lo := o) (len := leafCount (Record.xAt Cat K r i)) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
      refine InvL.cons' extCov H2 (fun z hz => by have := covers_idents hz; simp at this; omega) ?_
      intro b hb z ⟨h1, h2⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · simp only [entryCovers, partL] at h1 h2
        obtain ⟨-, g, hg, hw⟩ := h1
        obtain ⟨-, g', hg', hw'⟩ := h2
        have : g = g' := Option.some.inj (hg.symm.trans hg')
        subst this
        simp [winOK] at hw hw'; omega
      · have := H2.2 _ (List.mem_cons_of_mem _ hb) z h2
        have h1' := covers_idents h1
        simp at h1'
        rcases List.mem_cons.mp hb with rfl | hb
        · have := covers_idents h2; simp only [portLens, List.length_map] at this; omega
        · rcases List.mem_cons.mp hb with rfl | hb
          · have := covers_cup h2; omega
          · rw [List.mem_singleton.mp hb] at h2
            have := covers_idents h2; omega
    refine ⟨?_, ?_, ?_⟩
    · cases hd : (Record.envParts' Cat leg cands K r i a).disc with
      | none => exact InvL.nil _ _
      | some da => exact HD da
    · cases hd : (Record.envParts' Cat leg cands K r i a).disc with
      | none => exact InvL.nil _ _
      | some da => exact (HD da).prefL _
    · cases hq : (Record.envParts' Cat leg cands K r i a).port with
      | none => exact InvL.nil _ _
      | some t =>
          cases t with
          | ident w => exact HP w
          | _ => exact InvL.nil _ _
  next a k heq =>
    have hpe' := hpe.symm
    rw [heq] at hpe'
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff] at hpe'
    obtain ⟨x, hx, -⟩ := hpe'
    have ha : a < i := by by_contra h; rw [if_neg h] at hx; cases hx
    rw [if_pos ha] at hx
    have H := hbend i o a k hi heq hs (fun o' => ih a ha o' (by omega) (by rw [hx]; rfl))
    rw [Record.letterEs', dif_pos hi] at H
    split at H <;> simp_all
  next m a heq =>
    rw [heq] at hpe
    replace hpe := hpe.symm
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpe
    obtain ⟨x, hx, y, hy, hxy⟩ := hpe
    have ha : a < i := by by_contra h; rw [if_neg h] at hx; cases hx
    have hb : m < i := by by_contra h; rw [if_neg h] at hy; cases hy
    rw [if_pos ha] at hx
    rw [if_pos hb] at hy
    subst hxy
    have IA := ih a ha o (by omega) (by rw [hx]; rfl)
    have IB := ih m hb (o + leafCount x) (by omega) (by rw [hy]; rfl)
    rw [xAt_of_plusAt Cat K r hx] at IA
    rw [xAt_of_plusAt Cat K r hy] at IB
    have h1 : Record.childOff Cat K r i [Step.compL] o = o := by
      simp only [Record.childOff, hxc, compressedBase]
    have h2 : Record.childOff Cat K r i [Step.compR] o = o + leafCount x := by
      simp only [Record.childOff, hxc, compressedBase]
    simp only [dif_pos ha, dif_pos hb, h1, h2]
    rw [hxc]
    have H : InvL extCov (innerL [Step.compL] (Record.letterEs' Cat K r leg cands ext a o).2.2 ++
        prefL [Step.compR] (Record.letterEs' Cat K r leg cands ext m (o + leafCount x)).2.1) o
        (leafCount (CExpr.comp x y)) :=
      InvL.append (IA.2.2.innerL _) (IB.2.1.prefL _) (Or.inl le_rfl) ⟨le_rfl, by simp [leafCount]⟩
        ⟨by omega, by simp [leafCount]; omega⟩
    exact ⟨H, H.prefL _, InvL.nil _ _⟩
  next a b heq =>
    rw [heq] at hpe
    replace hpe := hpe.symm
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpe
    obtain ⟨x, hx, y, hy, hxy⟩ := hpe
    have ha : a < i := by by_contra h; rw [if_neg h] at hx; cases hx
    have hb : b < i := by by_contra h; rw [if_neg h] at hy; cases hy
    rw [if_pos ha] at hx
    rw [if_pos hb] at hy
    subst hxy
    have IA := ih a ha o (by omega) (by rw [hx]; rfl)
    have IB := ih b hb (o + leafCount x) (by omega) (by rw [hy]; rfl)
    rw [xAt_of_plusAt Cat K r hx] at IA
    rw [xAt_of_plusAt Cat K r hy] at IB
    have h1 : Record.childOff Cat K r i [Step.compL] o = o := by
      simp only [Record.childOff, hxc, compressedBase]
    have h2 : Record.childOff Cat K r i [Step.compR] o = o + leafCount x := by
      simp only [Record.childOff, hxc, compressedBase]
    simp only [dif_pos ha, dif_pos hb, h1, h2]
    have HB : InvL extCov (innerL [Step.compL] (Record.letterEs' Cat K r leg cands ext a o).2.2 ++
        prefL [Step.compR] (Record.letterEs' Cat K r leg cands ext b (o + leafCount x)).2.1) o
        (leafCount (Record.xAt Cat K r i)) := by
      rw [hxc]
      exact InvL.append (IA.2.2.innerL _) (IB.2.1.prefL _) (Or.inl le_rfl) ⟨le_rfl, by simp [leafCount]⟩
        ⟨by omega, by simp [leafCount]; omega⟩
    have HA : ∀ ls : List ℕ, ls.length ≤ leafCount y →
        InvL extCov (partL [] (o + leafCount x) (.front ls 0 0 none) ::
          (Record.letterEs' Cat K r leg cands ext a o).1) o (leafCount (Record.xAt Cat K r i)) := by
      intro ls hls
      rw [hxc]
      exact InvL.cons (lo₁ := o + leafCount x) (n₁ := leafCount y) (fun z hz => by
          have := covers_front hz; omega) IA.1 (Or.inr le_rfl) ⟨by omega, by simp only [leafCount]; omega⟩
        ⟨le_rfl, by simp [leafCount]⟩
    have hly : ((leavesFrom (Record.xAt Cat K r b) 0).filterMap fun e => match e.2 with
        | .identity q => some (portWordAt (Cat.plusProgram r.program) q).length
        | _ => none).length ≤ leafCount y := by
      rw [xAt_of_plusAt Cat K r hy]; exact filterMap_leaves_le _ _ _
    split
    · split
      · exact ⟨HA _ hly, (HA _ hly).prefL _, InvL.nil _ _⟩
      · exact ⟨HB, HB.prefL _, InvL.nil _ _⟩
    · exact ⟨HB, HB.prefL _, InvL.nil _ _⟩
  next c0 a heq =>
    rw [heq] at hpe
    replace hpe := hpe.symm
    simp only [PlusCatalogue.nodePlus] at hpe
    have ha : a < i := by by_contra h; rw [if_neg h] at hpe; cases hpe
    rw [if_pos ha] at hpe
    have h0 : Record.childOff Cat K r i [] o = o := by simp only [Record.childOff, compressedBase]
    simp only [dif_pos ha, h0]
    have := ih a ha o (by omega) (by rw [hpe]; rfl)
    rwa [xAt_of_plusAt Cat K r hpe, ← hxc] at this
  next heq =>
    have hch : ∀ a' p, WrapChild r.exprs[i] a' p →
        Inv3 extCov (if h : a' < i then Record.letterEs' Cat K r leg cands ext a' (Record.childOff Cat K r i p o)
          else ([], [], [])) (Record.childOff Cat K r i p o) (leafCount (Record.xAt Cat K r a')) := by
      intro a' p hw
      obtain ⟨x, hx, -⟩ := hw.sub (Cat := Cat) (ws := r.program) (K := K) hpe.symm
      have ha' : a' < i := by by_contra h; rw [if_neg h] at hx; cases hx
      rw [if_pos ha'] at hx
      rw [dif_pos ha']
      exact ih a' ha' _ (by omega) (by rw [hx]; rfl)
    have H := hext i o (fun a p => if h : a < i then Record.letterEs' Cat K r leg cands ext a
      (Record.childOff Cat K r i p o) else ([], [], [])) hi (by rw [heq]; trivial) hs hch
    exact ⟨H.1, H.2, InvL.nil _ _⟩
  next heq =>
    have hch : ∀ a' p, WrapChild r.exprs[i] a' p →
        Inv3 extCov (if h : a' < i then Record.letterEs' Cat K r leg cands ext a' (Record.childOff Cat K r i p o)
          else ([], [], [])) (Record.childOff Cat K r i p o) (leafCount (Record.xAt Cat K r a')) := by
      intro a' p hw
      obtain ⟨x, hx, -⟩ := hw.sub (Cat := Cat) (ws := r.program) (K := K) hpe.symm
      have ha' : a' < i := by by_contra h; rw [if_neg h] at hx; cases hx
      rw [if_pos ha'] at hx
      rw [dif_pos ha']
      exact ih a' ha' _ (by omega) (by rw [hx]; rfl)
    have H := hext i o (fun a p => if h : a < i then Record.letterEs' Cat K r leg cands ext a
      (Record.childOff Cat K r i p o) else ([], [], [])) hi (by rw [heq]; trivial) hs hch
    exact ⟨H.1, H.2, InvL.nil _ _⟩
  next heq =>
    have hch : ∀ a' p, WrapChild r.exprs[i] a' p →
        Inv3 extCov (if h : a' < i then Record.letterEs' Cat K r leg cands ext a' (Record.childOff Cat K r i p o)
          else ([], [], [])) (Record.childOff Cat K r i p o) (leafCount (Record.xAt Cat K r a')) := by
      intro a' p hw
      obtain ⟨x, hx, -⟩ := hw.sub (Cat := Cat) (ws := r.program) (K := K) hpe.symm
      have ha' : a' < i := by by_contra h; rw [if_neg h] at hx; cases hx
      rw [if_pos ha'] at hx
      rw [dif_pos ha']
      exact ih a' ha' _ (by omega) (by rw [hx]; rfl)
    have H := hext i o (fun a p => if h : a < i then Record.letterEs' Cat K r leg cands ext a
      (Record.childOff Cat K r i p o) else ([], [], [])) hi (by rw [heq]; trivial) hs hch
    exact ⟨H.1, H.2, InvL.nil _ _⟩
  next heq =>
    have hch : ∀ a' p, WrapChild r.exprs[i] a' p →
        Inv3 extCov (if h : a' < i then Record.letterEs' Cat K r leg cands ext a' (Record.childOff Cat K r i p o)
          else ([], [], [])) (Record.childOff Cat K r i p o) (leafCount (Record.xAt Cat K r a')) := by
      intro a' p hw
      obtain ⟨x, hx, -⟩ := hw.sub (Cat := Cat) (ws := r.program) (K := K) hpe.symm
      have ha' : a' < i := by by_contra h; rw [if_neg h] at hx; cases hx
      rw [if_pos ha'] at hx
      rw [dif_pos ha']
      exact ih a' ha' _ (by omega) (by rw [hx]; rfl)
    have H := hext i o (fun a p => if h : a < i then Record.letterEs' Cat K r leg cands ext a
      (Record.childOff Cat K r i p o) else ([], [], [])) hi (by rw [heq]; trivial) hs hch
    exact ⟨H.1, H.2, InvL.nil _ _⟩
  next => exact ⟨InvL.nil _ _, InvL.nil _ _, InvL.nil _ _⟩

/-- **The entries of the root are pairwise apart**, the premise of `letterMapD'_eq_of_apart`. -/
theorem letterEs'_root_apart (ext : ExtLetterEs) (hext : ExtApart Cat K r extCov ext)
    (hbend : ∀ i o a k (hi : i < r.exprs.length), r.exprs[i] = .bend a k → (r.plusAt Cat (rleg) K i).isSome →
      (∀ o', Inv3 extCov (Record.letterEs' Cat K r leg cands ext a o') o' (leafCount (Record.xAt Cat K r a))) →
      Inv3 extCov (Record.letterEs' Cat K r leg cands ext i o) o (leafCount (Record.xAt Cat K r i)))
    (hroot : r.rootNode < r.exprs.length) (hs : (r.plusAt Cat (rleg) K r.rootNode).isSome) :
    (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1.Pairwise (CoverApart extCov) :=
  (letterEs'_apart Cat K r leg cands extCov ext hext hbend r.rootNode 0 hroot hs).1.1

end SymPlGH.Paper.Section14Composite
