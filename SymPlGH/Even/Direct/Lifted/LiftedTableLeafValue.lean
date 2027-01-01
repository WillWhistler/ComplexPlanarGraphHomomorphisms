module

public import SymPlGH.Even.Direct.Lifted.LiftedTableLeafL
public import SymPlGH.Even.Direct.TD.TDOracleMixLeafP
public import SymPlGH.Even.Direct.Route.RouteSlotKinds
public import SymPlGH.Even.Direct.Table.TableFlowKinds
public import SymPlGH.Even.Direct.Table.TableFlowTransport
public import SymPlGH.Even.Direct.Elim.ElimTypedState
public import SymPlGH.Even.Direct.Elim.ElimPositions
public import SymPlGH.Even.Direct.Elim.ElimOwnerTableKinds

/-!
# The value of an island leaf read at the lifts of a leaf

Lemmas 14.34 and 14.37, read at the typed datum (Lemma 14.24).

The value of a leaf (`leafTableVal`) reads every segment of its target, of one letter, at four slots: the letter, its
dual twice, the letter, under the member of the segment. Read by the members at the lifts of a leaf (`leafLiftsL`),
every reference is read at its own lift, the letter at the lift after the letters before it and its dual at the lift
after the letter, as `leafRead` reads the leaf (`denAtL_leafTableVal`), with the letters of the segments and their
duals typed at the lifts of the leaf (`letters_leafRead`); the value is typed there when the segments of the target
are typed from the lift of the leaf (`typedSelLM_leafTableVal`). The read letters of a typed image are the letters of
its expression typed at the lifts of its readers (`readLetters_typedImage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## The read letters of a typed image -/

/-- An expression retyped along equalities of its words reads the letters it reads. -/
theorem readLetters_castExpr' {n : ℕ} {S : CouponSignature n} {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : OExpr S u v) : Expr.readLetters (Bend.castExpr hu hv e) = Expr.readLetters e := by
  subst hu hv
  rfl

section TypedReads

variable {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)

/-- An expression over any signature has one reader letter at each of its reader slots. -/
theorem length_readLetters_expr : ∀ {u v : List (Fin n)} (e : OExpr S u v),
    (Expr.readLetters e).length = (readSlots e).length
  | _, _, .coupon _ => rfl
  | _, _, .id _ => by simp [Expr.readLetters, readSlots]
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
      simp only [Expr.readLetters, readSlots, List.length_append, List.length_map, length_readLetters_expr f,
        length_readLetters_expr g]
  | _, _, .tensor f g => by
      simp only [Expr.readLetters, readSlots, List.length_append, List.length_map, length_readLetters_expr f,
        length_readLetters_expr g]

/-- **The read letters of a typed image are the read letters of the expression typed at the lifts of its readers.** -/
theorem readLetters_typedImage : ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
    Expr.readLetters (LiftedLetters.typedImage I ρ e h) = List.zipWith T.lo (T.readLifts ρ e) (Expr.readLetters e)
  | ρ, _, _, .coupon k, _ => by
      show Expr.readLetters (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))) = []
      exact readLetters_castExpr' _ _ _
  | _, _, _, .id _, _ => rfl
  | _, _, _, .read _, _ => rfl
  | ρ, _, _, .comp f g, h => by
      show Expr.readLetters (LiftedLetters.typedImage I ρ f h.1) ++
          Expr.readLetters (LiftedLetters.typedImage I ρ g h.2) = List.zipWith T.lo (T.readLifts ρ f ++ T.readLifts ρ g) (Expr.readLetters f ++ Expr.readLetters g)
      rw [readLetters_typedImage ρ f h.1, readLetters_typedImage ρ g h.2,
        List.zipWith_append (by rw [T.length_readLifts, length_readLetters_expr])]
  | ρ, _, _, .tensor (v' := v') f g, h => by
      show Expr.readLetters (Bend.castExpr _ _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) (LiftedLetters.typedImage I ρ g h.2))) =
        List.zipWith T.lo (T.readLifts (leftLift T.σ v' ρ) f ++ T.readLifts ρ g)
          (Expr.readLetters f ++ Expr.readLetters g)
      rw [readLetters_castExpr']
      show Expr.readLetters (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) ++
        Expr.readLetters (LiftedLetters.typedImage I ρ g h.2) = _
      rw [readLetters_typedImage _ f h.1, readLetters_typedImage ρ g h.2,
        List.zipWith_append (by rw [T.length_readLifts, length_readLetters_expr])]

end TypedReads

/-! ## The value of a leaf read at the lifts of a leaf -/

section LeafRead

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

omit [Fintype H] in
/-- The value of a leaf on a segment and more segments: the segment, its dual twice and the segment under the member
of the segment, then the value of the rest. -/
theorem leafTableVal_cons {G : Type} (s : ℕ × Bool × Bool × ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (x : G)
    (ms : List G) :
    leafTableVal (R := R₀) (s :: l) (x :: ms) =
      .cat (.ref s.1 x s.2.1) (.cat (.ref s.1 x (!s.2.1)) (.cat (.ref s.1 x (!s.2.1))
        (.cat (.ref s.1 x s.2.1) (leafTableVal l ms)))) := by
  simp only [leafTableVal, leafSegs, leafMems, List.flatMap_cons, dualSegs, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rfl

omit [Fintype H] in
/-- The value of a leaf with its members mapped is the value of the leaf on the mapped members. -/
alias map_leafTableVal := SymPlGH.Record.Direct.leafTableVal_map

omit [Fintype H] in
/-- The value of a leaf has no repeated reference. -/
theorem noDupRef_leafTableVal {G : Type} (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G) :
    EvenProg.NoDupRef (leafTableVal (R := R₀) l ms) :=
  noDupRef_segSel _ _

/-- **The value of a leaf read by the members at the lifts of a leaf** (Lemma 13.25): from the lift
`m`, along the permutations of the letters of its segments, the segment `j` at the lift after the letters of the
segments before it, its dual at the lift after the letter, as `leafRead` reads it. -/
theorem denAtL_leafTableVal : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List 𝕄) (m : H), (∀ s ∈ l, P.len s.1 = 1) →
    l.length = ms.length →
    denAtL T lo tl loT hτ pv D₀ untyped hcount P κ (leafLiftsL m (l.map fun s => T.σ (lo (segDecoLetter P s).1)))
        (leafTableVal l ms) =
      (𝓡).leafRead P (fun j => (𝓡).after m ((l.take j).map fun s => lo (segDecoLetter P s).1)) l ms
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | s :: l, x :: ms, m, h1, hl => by
      have hs : P.len s.1 = 1 := h1 s List.mem_cons_self
      have hs' : P.len (s.1, !s.2.1, !s.2.2.1, s.2.2.2).1 = 1 := hs
      have d1 := decoWordAt_segDecoLetter (P := P) hs
      have d2 := decoWordAt_segDecoLetter (P := P) hs'
      rw [segDecoLetter_dual hs] at d2
      have ih := denAtL_leafTableVal l ms (T.σ (lo (segDecoLetter P s).1) * m)
        (fun s' hs'' => h1 s' (List.mem_cons_of_mem s hs'')) (by simpa using hl)
      have e1 : (𝓡).leafRead P (fun j => (𝓡).after m (((s :: l).take j).map fun s => lo (segDecoLetter P s).1))
          (s :: l) (x :: ms) =
          [(𝓡).sel m x (segDecoLetter P s),
            (𝓡).sel (T.σ (lo (segDecoLetter P s).1) * m : H) x (DecoLetter.dual (segDecoLetter P s)),
            (𝓡).sel (T.σ (lo (segDecoLetter P s).1) * m : H) x (DecoLetter.dual (segDecoLetter P s)),
            (𝓡).sel m x (segDecoLetter P s)] ++
          (𝓡).leafRead P (fun j => (𝓡).after (T.σ (lo (segDecoLetter P s).1) * m : H)
            ((l.take j).map fun s => lo (segDecoLetter P s).1)) l ms :=
        MemberReading.leafRead_cons (𝓡) P _ s l x ms
      refine Eq.trans ?_ e1.symm
      rw [← ih, leafTableVal_cons]
      simp only [List.map_cons, leafLiftsL, denAtL, refLiftL, d1, d2, decoSelLetters, List.map_cons, List.map_nil,
        List.length_cons, List.headD_cons, List.cons_append, List.drop_succ_cons, List.nil_append]
      rfl

/-- **The letters of a leaf read at the lifts of a leaf** are the letters of its segments, each with its dual twice
between, typed at the lifts of the leaf. -/
theorem letters_leafRead (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) :
    ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List 𝕄) (m : H), l.length = ms.length →
    SelWord.letters ((𝓡).leafRead P (fun j => (𝓡).after m ((l.take j).map fun s => lo (segDecoLetter P s).1)) l
        ms) =
      List.zipWith T.lo (leafLiftsL m (l.map fun s => T.σ (lo (segDecoLetter P s).1)))
        ((l.map fun s => (segDecoLetter P s).1).flatMap fun y => [lo y, lo (dualLetter y), lo (dualLetter y), lo y])
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | s :: l, x :: ms, m, hl => by
      have ih := letters_leafRead hlt l ms (T.σ (lo (segDecoLetter P s).1) * m) (by simpa using hl)
      have e1 : (𝓡).leafRead P (fun j => (𝓡).after m (((s :: l).take j).map fun s => lo (segDecoLetter P s).1))
          (s :: l) (x :: ms) =
          [(𝓡).sel m x (segDecoLetter P s),
            (𝓡).sel (T.σ (lo (segDecoLetter P s).1) * m : H) x (DecoLetter.dual (segDecoLetter P s)),
            (𝓡).sel (T.σ (lo (segDecoLetter P s).1) * m : H) x (DecoLetter.dual (segDecoLetter P s)),
            (𝓡).sel m x (segDecoLetter P s)] ++
          (𝓡).leafRead P (fun j => (𝓡).after (T.σ (lo (segDecoLetter P s).1) * m : H)
            ((l.take j).map fun s => lo (segDecoLetter P s).1)) l ms :=
        MemberReading.leafRead_cons (𝓡) P _ s l x ms
      erw [e1]
      rw [SelWord.letters, List.map_append]
      simp only [SelWord.letters] at ih
      erw [ih]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, leafLiftsL, List.cons_append, List.nil_append,
        List.zipWith_cons_cons]
      show loT (tl _ m) :: loT (tl _ _) :: loT (tl _ _) :: loT (tl _ m) :: _ = _
      simp only [hlt]
      rfl

end LeafRead

/-! ## The typing of a leaf at the lifts of a leaf -/

section LeafTyped

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (P : DecoProgram)
  (hmate : ∀ x : Letter, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)

include hmate in
/-- **The value of a leaf is typed at the lifts of a leaf** (Lemmas 14.24 and 14.37) when every segment of its target is
typed under its member from the lift of the leaf: the dual of a segment, read at the lift after its letter, types its
node exactly when the segment does (`typesPort_flip`). -/
theorem typedSelLM_leafTableVal : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
    (m : H), (∀ s ∈ l, P.len s.1 = 1) → l.length = ms.length →
    (∀ j < l.length, SegTyped T lo st (fun h => (pv h).right) P (segPairs l) m j (ms.getD j 1).right) →
    TypedSelLM hτ st pv P (lo := lo) (leafTableVal l ms)
      (leafLiftsL m (l.map fun s => T.σ (lo (segDecoLetter P s).1)))
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | s :: l, x :: ms, m, h1, hl, hty => by
      have hs : P.len s.1 = 1 := h1 s List.mem_cons_self
      have d1 := decoWordAt_segDecoLetter (P := P) hs
      have hs' : P.len (s.1, !s.2.1, !s.2.2.1, s.2.2.2).1 = 1 := hs
      have d2 := decoWordAt_segDecoLetter (P := P) hs'
      have h0 := hty 0 (by simp)
      simp only [SegTyped, segPairs, List.map_cons, List.getD_cons_zero, List.take_zero, segsLetters,
        List.flatMap_nil, wordPerm_nil, one_mul] at h0
      have hflip := (typesPort_flip T lo st (fun h => (pv h).right) P hmate (s.1, s.2.1) (m * x.right)).mpr h0
      have hseg : segLetters lo P (s.1, s.2.1) = [lo (segDecoLetter P s).1] := by
        simp only [segLetters, d1, List.map_cons, List.map_nil]
      rw [hseg, wordPerm_cons, wordPerm_nil, one_mul, ← mul_assoc] at hflip
      have ih := typedSelLM_leafTableVal l ms (T.σ (lo (segDecoLetter P s).1) * m)
        (fun s' hs'' => h1 s' (List.mem_cons_of_mem s hs'')) (by simpa using hl) fun j hj => by
          have h := hty (j + 1) (by simpa using hj)
          simp only [SegTyped, segPairs, List.map_cons, List.getD_cons_succ, List.take_succ_cons, segsLetters,
            List.flatMap_cons, wordPerm_append] at h ⊢
          rw [hseg, wordPerm_cons, wordPerm_nil, one_mul] at h
          rw [← mul_assoc]
          exact h
      rw [leafTableVal_cons]
      simp only [List.map_cons, leafLiftsL, TypedSelLM, decoSelLetters, d1, d2, List.map_cons, List.map_nil,
        List.length_singleton, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
        List.headD_cons]
      exact ⟨h0, hflip, hflip, h0, ih⟩

end LeafTyped

end SymPlGH.Record.Direct
