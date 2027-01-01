module

public import SymPlGH.Even.Direct.TermPar4Walk
public import SymPlGH.Even.Direct.TD.TDStripPairs

/-!
# Four leaf outputs keyed jointly

Lemmas 14.36 and 14.37, at the typed datum, read at the lifts (Lemma 13.25).

The output handle of the walk at the lifts (`tdHoutLS`) outputs at an occurrence, a reader and a layer of readers an
explicit word typed from the left lift of its output word; at an identity its input; at a read cup its oracle value; at
a read cap the empty word; at a table entry its input, an explicit word, the new current of a transport followed by a
prefix of its input, or the output of a strip kept on the two runs of its oracle value (`TableOut4`). Four terms keyed
jointly denote words of the same letters (`Par4.letters_eq`), and the letters of the outputs of an expression depend
only on those of its input (`letters_outSel_congr`); so a table entry read at four readings taking the same branches
(the slot labels of its typed image defined at the four oracle values or at none, the same reference of a transport,
four pairs of runs of a strip or none) outputs one of these forms (`tableOut4_memoHoutST`). Read at four readings with
their labels, the pruned outputs of a leaf are then keyed jointly (`Par4`) at the left lift of its output when the
pruned inputs are at the left lift of its input (`par4_tdHoutLS`), when the codes of the readers are slots at the four
tuples, the labels of a layer of readers are read there and the oracle values of a read cup are keyed jointly. The
typed oracle values on the running lifts of their letters are keyed jointly at the start of the run (`par4_typedSelL`),
with the pairs of the values of the group words of their members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

section OutLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- **The letters of the output words of an expression depend only on the letters of its input** (as
`letters_outSel`), on inputs whose letters read by `φ` are its input word read by `φ`, when the coupons output words
with the output letters read by `φ` and letters depending only on those of their inputs: at any two labellings and two
inputs with the same letters, the outputs have the same letters, read by `φ` the output word. -/
theorem letters_outSel_congr {α : Type} (φ : Fin R.letters → α)
    (hcU : ∀ k g (su : SelWord R), su.letters.map φ = (R.signature.input k).map φ →
      (couponOut k g su).letters.map φ = (R.signature.output k).map φ)
    (hc_l : ∀ k g g' (su su' : SelWord R), su.letters = su'.letters → su.letters.map φ = (R.signature.input k).map φ →
      (couponOut k g su).letters = (couponOut k g' su').letters) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e)
      (su su' : SelWord R), su.letters = su'.letters → su.letters.map φ = u.map φ →
        (outSel couponOut e ℓ su).letters = (outSel couponOut e ℓ' su').letters ∧
          (outSel couponOut e ℓ su).letters.map φ = v.map φ
  | _, _, .coupon k, g, g', su, su', h, hf => ⟨hc_l k g g' su su' h hf, hcU k g su hf⟩
  | _, _, .id _, _, _, _, _, h, hf => ⟨h, hf⟩
  | _, _, .read _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | _, _, .comp f g, ℓ, ℓ', su, su', h, hf => by
      have h₁ := letters_outSel_congr φ hcU hc_l f ℓ.2.1 ℓ'.2.1 su su' h hf
      exact letters_outSel_congr φ hcU hc_l g ℓ.2.2 ℓ'.2.2 _ _ h₁.1 h₁.2
  | _, _, .tensor (u := u) (u' := u') (v := v) (v' := v') f g, ℓ, ℓ', su, su', h, hf => by
      have hlt : ∀ (s : SelWord R) (n : ℕ), SelWord.letters (s.take n) = (SelWord.letters s).take n :=
        fun s n => List.map_take ..
      have hld : ∀ (s : SelWord R) (n : ℕ), SelWord.letters (s.drop n) = (SelWord.letters s).drop n :=
        fun s n => List.map_drop ..
      have hu : (u.map φ).length = u.length := List.length_map ..
      have ht := letters_outSel_congr φ hcU hc_l f ℓ.2.1 ℓ'.2.1
        (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)) (SelWord.move (R.topLabel g ℓ'.2.2) (su'.take u.length))
        (by rw [SelWord.letters_move, SelWord.letters_move, hlt, hlt, h])
        (by rw [SelWord.letters_move, hlt, List.map_take, hf, List.map_append, List.take_left' hu])
      have hd := letters_outSel_congr φ hcU hc_l g ℓ.2.2 ℓ'.2.2 (su.drop u.length) (su'.drop u.length)
        (by rw [hld, hld, h])
        (by rw [hld, List.map_drop, hf, List.map_append, List.drop_left' hu])
      simp only [outSel]
      refine ⟨?_, ?_⟩
      · rw [SelWord.letters_append, SelWord.letters_append, ht.1, hd.1]
      · rw [SelWord.letters_append, List.map_append, List.map_append, ht.2, hd.2]

end OutLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

section Leaves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : Fin 4 → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ i u, TypesNode T lo st tw P i u → TypesNode T lo st tw P i (κ i))
  (hΓ : ∀ j h, pv j h ∈ Γ) (hpvr : ∀ j h, (pv j h).right = tw h)
  (hpv4 : ∀ h, Comm4 hτ hq hop fun j => pv j h) (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
  (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" j => tdReading (D₀ j) loT untyped hcount (fun h => (pv j h).left) P act κ
set_option quotPrecheck false in
local notation "AL4" j => liftSelTyped T readers hreaders untyped hun act PT (DT j) hunlo hS
  (refCons_typed T untyped lo tl P (DT j) hmate hdual (tdReading_lo_typed lo tl loT P untyped hcount κ (D₀ j)
    (fun h => (pv j h).left) hlo) hunlo)

/-! ## The typed oracle values -/

variable (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

include hmate hdual hlo hunlo in
/-- **The typed oracle values on the running lifts of their letters from a lift are keyed jointly at the lift**
(Lemmas 13.25, 14.36 and 14.37; as `keyedAt_typedSelL`), when they are typed (`TypedSelL`) at those
lifts with the twists `two` of the pairs `po` of their members, which lie in `Γ` and commute, the typing of the
ports at the twists `two` being the typing at `tw`: every reference with
letters sits at the port of its node read from the lift of its position, with the left parts of the pairs of its member
at the four readings, which pass the key check there and commute. The members of the oracle are read on a list of group
words of their own, which may extend the list of the decorations. -/
theorem par4_typedSelL (po : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (two : ℕ → H)
    (hΓo : ∀ w h, po w h ∈ Γ) (hpvro : ∀ w h, (po w h).right = two h)
    (hpv4o : ∀ h, Comm4 hτ hq hop fun w => po w h)
    (htp : ∀ (p : ℕ × Bool) (u : H), TypesPort T lo st two P p u → TypesPort T lo st tw P p u) :
    ∀ (σ₀ : DecoSel R₀ ℕ) (ls : List H) (l : H),
    TypedSelL T lo st two P σ₀ ls →
      ls.take (decoSelLetters lo P σ₀).length = runLifts l ((decoSelLetters lo P σ₀).map T.σ) →
        Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l
          (fun w => typedSelL T lo hreaders₀ P (σ₀.map fun h => (po w h).left) ls)
  | .lit s, ls, _, _, _ => Par4.lit (s := fun _ => T.selWordL R₀.readerCount hreaders₀ s ls) fun _ => rfl
  | .ref j m b, ls, l, hT, hls => by
      refine Par4.ref (a := (typedDecoPort T lo P (j, b) (refLiftL P j b ls)).1)
        (b := (typedDecoPort T lo P (j, b) (refLiftL P j b ls)).2) (k := fun w => (po w m).left) ?_
      by_cases hw : (decoWordAt P j b).length = 0
      · exact Or.inl (by rw [len_typedDecoPort lo tl P hdual hmate]; exact hw)
      have hhead : ls.headD 1 = l := by
        simp only [decoSelLetters, List.length_map] at hls
        rcases hw' : decoWordAt P j b with _ | ⟨t, w'⟩
        · exact (hw (by rw [hw']; rfl)).elim
        · rw [hw'] at hls
          cases ls with
          | nil => simp [runLifts] at hls
          | cons x ls' =>
              simp only [List.length_cons, List.take_succ_cons, List.map_cons, runLifts, List.cons.injEq] at hls
              simp [hls.1]
      have hr : refLiftL P j b ls = l := by
        unfold refLiftL
        rw [ite_eq_right hw, hhead]
      rw [hr]
      have hb : (typedDecoPort T lo P (j, b) l).2 = b := by
        unfold typedDecoPort
        cases b <;> rfl
      rw [hb]
      refine Or.inr ⟨j, portLiftAt T lo P j b l, fun w => po w m, rfl, fun w => hΓo w m,
        fun w => by rw [hpvro, hpvro], ?_, fun w t _ => ?_, hpv4o m⟩
      · have hT' : TypesPort T lo st tw P (j, b) (ls.headD 1 * two m) := htp _ _ hT
        rw [hhead, ← hpvro 0 m] at hT'
        exact hT'
      · rw [inv_mul_cancel, inv_one, act_one_of hτ.act hτ.mul]
  | .cat x y, ls, l, hT, hls => by
      rw [decoSelLetters, List.length_append, runLifts_map_append] at hls
      have hx : ls.take (decoSelLetters lo P x).length = runLifts l ((decoSelLetters lo P x).map T.σ) := by
        have h' := congrArg (List.take (decoSelLetters lo P x).length) hls
        rwa [List.take_take, Nat.min_eq_left (by omega),
          List.take_left' (by rw [length_runLifts, List.length_map])] at h'
      have hy : (ls.drop (decoSelLetters lo P x).length).take (decoSelLetters lo P y).length =
          runLifts (wordPerm T.σ (decoSelLetters lo P x) * l) ((decoSelLetters lo P y).map T.σ) := by
        have h' := congrArg (List.drop (decoSelLetters lo P x).length) hls
        rwa [List.drop_take, Nat.add_sub_cancel_left,
          List.drop_left' (by rw [length_runLifts, List.length_map])] at h'
      have e : (fun w => typedSelL T lo hreaders₀ P ((DecoSel.cat x y).map fun h => (po w h).left) ls) =
          fun w => .cat (typedSelL T lo hreaders₀ P (x.map fun h => (po w h).left) ls)
            (typedSelL T lo hreaders₀ P (y.map fun h => (po w h).left) (ls.drop (decoSelLetters lo P x).length)) :=
        funext fun w => by
          change DecoSel.cat _ (typedSelL T lo hreaders₀ P (y.map fun h => (po w h).left)
            (ls.drop (decoSelLetters lo P (x.map fun h => (po w h).left)).length)) = _
          rw [decoSelLetters_map]
      rw [e]
      refine Par4.cat (par4_typedSelL po two hΓo hpvro hpv4o htp x ls l hT.1 hx) ?_
      have hperm : selPerm T untyped (DecoSel.den PT (DT 0)
          (typedSelL T lo hreaders₀ P (x.map fun h => (po 0 h).left) ls)) = wordPerm T.σ (decoSelLetters lo P x) := by
        rw [typedSelL_eq_typedSelZ T lo hreaders₀ P (x.map fun h => (po 0 h).left) ls l (by rwa [decoSelLetters_map]),
          selPerm_den_typedSelZ lo tl loT hτ P (pv 0) (D₀ 0) untyped hcount κ hlo hdual hmate hunlo hreaders₀,
          decoSelLetters_map]
      rw [hperm]
      exact par4_typedSelL po two hΓo hpvro hpv4o htp y _ _ hT.2 hy
  | .dupRef _ _ _ _, _, _, _, _ => Par4.lit (s := fun _ => []) fun _ => rfl

/-! ## The leaf outputs -/

/-- **Four explicit words with the same letters are keyed jointly** at every lift. -/
theorem par4_of_lits {l : H} {σ : Fin 4 → DecoSel RT RT.Perms} {W : List (Fin RT.letters)}
    (h : ∀ w, ∃ s : SelWord RT, σ w = .lit s ∧ SelWord.letters s = W) :
    Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l σ := by
  choose s hs using h
  have e : σ = fun w => .lit (s w) := funext fun w => (hs w).1
  rw [e]
  exact Par4.lit fun w => by rw [(hs w).2, (hs 0).2]

/-- **Four terms keyed jointly denote words of the same letters** at their four readings. -/
theorem Par4.letters_eq {l : H} {σ : Fin 4 → DecoSel RT RT.Perms}
    (h : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l σ) (w : Fin 4) :
    SelWord.letters (DecoSel.den PT (DT w) (σ w)) = SelWord.letters (DecoSel.den PT (DT 0) (σ 0)) := by
  induction h with
  | lit hs =>
      simp only [DecoSel.den]
      exact hs w
  | ref _ =>
      rw [letters_den_ref, letters_den_ref]
      rfl
  | cat _ _ ihx ihy =>
      simp only [DecoSel.den_cat, SelWord.letters_append]
      rw [ihx, ihy]

variable {laws : RT.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  {X : CompressedExpansion R₀.signature} (stripL : ℕ → Bool) (inProgram outP : CExpr R₀.signature → H)
  (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
    {qs : List ℕ}, CExpr.expandVars X ws c = some (E, qs) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)

set_option quotPrecheck false in
local notation "HC" j => refCons_typed T untyped lo tl P (DT j) hmate hdual
  (tdReading_lo_typed lo tl loT P untyped hcount κ (D₀ j) (fun h => (pv j h).left) hlo) hunlo

variable (T) in
/-- **The new current of a transport** read at the reference `(i, fb)` of its decorated input word (Lemma 14.37): the
current letter after the travelling letters of the port word of the node `i` of the typed program in the orientation
`!fb`. -/
def trCurT (i : ℕ) (fb : Bool) : Fin RT.letters :=
  cl (trW tr (pw (eraseDecorated PT) i (!fb)).dropLast (lastCur (pw (eraseDecorated PT) i (!fb))))

/-- **The forms of the outputs of a table entry at four readings** (Lemma 14.37): the inputs;
explicit words with the same letters; explicit words with the same letters and the permutation `1` followed by the
first `n` letters of the inputs (a transport); or two parts keyed jointly with explicit words of the same letters
between them (a strip kept on the runs of its oracle value). -/
def TableOut4 (out : Fin 4 → DecoSel RT RT.Perms) (inp : Fin 4 → DecoSel RT RT.Perms) (l : H) : Prop :=
  (∀ w, out w = inp w) ∨
    (∃ tv : Fin 4 → SelWord RT, (∀ w, SelWord.letters (tv w) = SelWord.letters (tv 0)) ∧ ∀ w, out w = .lit (tv w)) ∨
    (∃ (sl : Fin 4 → SelWord RT) (n : ℕ), (∀ w, SelWord.letters (sl w) = SelWord.letters (sl 0)) ∧
      selPerm T untyped (sl 0) = 1 ∧ ∀ w, out w = .cat (.lit (sl w)) (DecoSel.take PT (DT w) n (inp w))) ∨
    (∃ (x y : Fin 4 → DecoSel RT RT.Perms) (mid : Fin 4 → SelWord RT), (∀ w, NoDupRef (x w) ∧ NoDupRef (y w)) ∧
      Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l (fun w => pruneSel PT (x w)) ∧
      (∀ w, SelWord.letters (mid w) = SelWord.letters (mid 0)) ∧
      Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
        (selPerm T untyped (mid 0) * (selPerm T untyped (DecoSel.den PT (DT 0) (x 0)) * l))
        (fun w => pruneSel PT (y w)) ∧
      ∀ w, out w = .cat (x w) (.cat (.lit (mid w)) (y w)))

include hun hpos hlo hdual hsd hmate hκ hΓ hpvr hpv4 hinj hunlo hinP houtP hleafU in
/-- **The pruned outputs of a leaf at four readings are keyed jointly when those of its table entries take one of the
forms `TableOut4`** (Lemmas 13.25, 14.36 and 14.37; as
`keyedAt_tdHoutLS`): the explicit words of an occurrence, a reader and a layer of readers have the letters of their
output words; an identity outputs its input, a read cup its oracle value, a read cap the empty word. -/
theorem par4_tdHoutLS_of_tableOut4 [RT.PrincipalReaders]
    (Or Ir : Fin 4 → ℕ → DecoSel RT RT.Perms) (hO : ∀ w off, NoDupRef (Or w off))
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (s : CExpr R₀.signature) (hs : IsLeafC s) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws s = some (E, ps)) (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
    (σ : (w : Fin 4) → (AL4 w).Sel) (hσ : ∀ w, ((AL4 w).den (σ w)).map Sigma.fst = E.1)
    (hreadU : ∀ a, s = .read a → ∀ w, ∃ t : Fin d, (y w).head? = some t ∧ t.val < readers a)
    (hselU : ∀ ls, s = .select ls → ∀ w, ∃ ℓ, readsLabelsL R₀.signature RT.Perms readers ls (y w) = some ℓ)
    (hcup : ∀ q', s = .cup q' →
      Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (outP s) ρ) (fun w => pruneSel PT (Or w off)))
    (htable : ∀ lab a b, s = .table lab a b →
      TableOut4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
        (fun w => memoHoutST laws T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr stripL (Or w) (Ir w) s ρ off
          (σ w).1) (fun w => (σ w).1) (permLift (outP s) ρ))
    (hP : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (inProgram s) ρ)
      (fun w => pruneSel PT (σ w).1)) :
    Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (outP s) ρ)
      (fun w => pruneSel PT (tdHoutLS T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws
        couponOut cl tr trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) s (y w) off ρ (σ w)).1) := by
  have hU : (∀ k, s ≠ .occ k) → permLift (outP s) ρ = permLift (inProgram s) ρ := by
    intro hk
    rw [hinP s hE, houtP s hE, hleafU s hs hk hE]
  cases s with
  | comp f g => exact hs.elim
  | tensor f g => exact hs.elim
  | occ k =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      refine par4_of_lits lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
        (W := T.word (R₀.signature.output k) (leftLift T.σ (R₀.signature.output k) ρ)) fun w => ⟨_, rfl, ?_⟩
      exact T.letters_selWord readers hreaders _ _ (couponLetters ρ k _ _ (hσ w))
  | read a =>
      refine par4_of_lits lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
        (W := T.word [a] (leftLift T.σ [a] ρ)) fun w => ?_
      obtain ⟨t, ht, hlt⟩ := hreadU a rfl w
      refine ⟨T.selWord readers hreaders [⟨a, ⟨t.val, hlt⟩⟩] (leftLift T.σ [a] ρ), ?_,
        T.letters_selWord readers hreaders _ _ rfl⟩
      rw [tdHoutLS_of_not T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr
        trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) rfl]
      simp only [tdHoutL, ht, hlt, ↓reduceDIte]
      rfl
  | select ls =>
      have hl : E.1 = ls := by
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, -⟩ := hE
        rfl
      refine par4_of_lits lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
        (W := T.word ls (leftLift T.σ ls ρ)) fun w => ?_
      obtain ⟨ℓ, hℓ⟩ := hselU ls rfl w
      refine ⟨T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ ((AL4 w).den (σ w)))
        (leftLift T.σ ls ρ), ?_, T.letters_selWord readers hreaders _ _
          (T.letters_outSelL couponLetters ρ (readsOn ls) ℓ _ (by rw [← hl]; exact hσ w))⟩
      rw [tdHoutLS_of_not T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr
        trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) rfl]
      simp only [tdHoutL, hℓ]
      rfl
  | identity w' =>
      rw [hU (fun _ h => by cases h)]
      have e : (fun w => pruneSel PT (tdHoutLS T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀
          ws couponOut cl tr trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) (.identity w') (y w) off ρ
            (σ w)).1) = fun w => pruneSel PT (σ w).1 := funext fun w => by
        rw [tdHoutLS_of_not T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr
          trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) rfl]
        change pruneSel PT (toAL T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) (σ w).1).1 = _
        rw [toAL_of_noDupRef T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) (σ w).2]
      rw [e]
      exact hP
  | cup w' =>
      have e : (fun w => pruneSel PT (tdHoutLS T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀
          ws couponOut cl tr trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) (.cup w') (y w) off ρ
            (σ w)).1) = fun w => pruneSel PT (Or w off) := funext fun w => by
        rw [tdHoutLS_of_not T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr
          trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) rfl]
        change pruneSel PT (toAL T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) (Or w off)).1 = _
        rw [toAL_of_noDupRef T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) (hO w off)]
      rw [e]
      exact hcup w' rfl
  | cap w' =>
      refine par4_of_lits lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (W := []) fun w => ⟨[], ?_, rfl⟩
      rw [tdHoutLS_of_not T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr
        trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) rfl]
      change pruneSel PT (toAL T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) (.lit [])).1 = _
      rw [toAL_of_noDupRef T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) (τ := .lit []) trivial]
      rfl
  | table lab a b =>
      have hval : ∀ w, (tdHoutLS T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut
          cl tr trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) (.table lab a b) (y w) off ρ (σ w)) =
          toAL T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w)
            (memoHoutST laws T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr stripL (Or w) (Ir w)
              (.table lab a b) ρ off (σ w).1) := fun w => by
        by_cases hst : isStripT stripL trLabel (CExpr.table (S := R₀.signature) lab a b) = true
        · exact tdHoutLS_eq_strip T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws
            couponOut cl tr trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) hst (y w) off ρ (σ w)
        · have hst' : isStripT stripL trLabel (CExpr.table (S := R₀.signature) lab a b) = false := by simpa using hst
          rw [tdHoutLS_of_not T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl
            tr trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) hst',
            memoHoutST_of_not T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL (Or w)
              (Ir w) hst' ρ off (σ w).1]
          rfl
      rcases htable lab a b rfl with hA | ⟨tv, htv, hB⟩ | ⟨sl, n, hsl, hsl1, hC⟩ | ⟨x, z', mid, hnd, hx, hmid, hz', hD⟩
      · dsimp only at hA
        rw [hU (fun _ h => by cases h)]
        have e : (fun w => pruneSel PT (tdHoutLS T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀
            table₀ ws couponOut cl tr trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) (.table lab a b)
              (y w) off ρ (σ w)).1) = fun w => pruneSel PT (σ w).1 := funext fun w => by
          rw [hval w, hA w, toAL_of_noDupRef T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) (σ w).2]
        rw [e]
        exact hP
      · refine par4_of_lits lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (W := SelWord.letters (tv 0))
          fun w => ⟨tv w, ?_, htv w⟩
        dsimp only at hB
        rw [hval w, hB w, toAL_of_noDupRef T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w)
          (τ := .lit (tv w)) trivial]
        rfl
      · dsimp only at hC
        have e : (fun w => pruneSel PT (tdHoutLS T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀
            table₀ ws couponOut cl tr trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) (.table lab a b)
              (y w) off ρ (σ w)).1) = fun w => .cat (.lit (sl w))
                (pruneSel PT (DecoSel.take PT (DT w) n (pruneSel PT (σ w).1))) := funext fun w => by
          rw [hval w, hC w, toAL_of_noDupRef T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w)
            (τ := .cat (.lit (sl w)) (DecoSel.take PT (DT w) n (σ w).1))
            ⟨trivial, EvenProg.noDupRef_take PT (DT w) _ _ (σ w).2⟩, pruneSel_take_pruneSel]
          rfl
        rw [e]
        refine Par4.cat (Par4.lit hsl) ?_
        have h1 : selPerm T untyped (DecoSel.den PT (DT 0) (.lit (sl 0))) = 1 := hsl1
        rw [h1, one_mul, hU (fun _ h => by cases h)]
        exact par4_take lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun hlo hdual hmate hunlo hpos hsd hκ hΓ
          hpvr hpv4 hinj n hP
      · dsimp only at hD
        have e : (fun w => pruneSel PT (tdHoutLS T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀
            table₀ ws couponOut cl tr trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) (.table lab a b)
              (y w) off ρ (σ w)).1) = fun w => .cat (pruneSel PT (x w)) (.cat (.lit (mid w)) (pruneSel PT (z' w))) :=
          funext fun w => by
            rw [hval w, hD w, toAL_of_noDupRef T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w)
              (τ := .cat (x w) (.cat (.lit (mid w)) (z' w))) ⟨(hnd w).1, trivial, (hnd w).2⟩]
            rfl
        rw [e]
        refine Par4.cat hx (Par4.cat (Par4.lit hmid) ?_)
        rw [den_pruneSel]
        exact hz'


/-- **At a table entry the output handle with the strips on their oracle values is the typed term of `memoHoutST`.** -/
theorem tdHoutLS_table (w : Fin 4) (Or Ir : ℕ → DecoSel RT RT.Perms) (lab : ℕ) (a b : ℕ × Bool) (y : List (Fin d))
    (off : ℕ) (ρ : H) (σ : (AL4 w).Sel) :
    tdHoutLS T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr trLabel hr
        (laws := laws) couponOutL code stripL Or Ir (.table lab a b) y off ρ σ =
      toAL T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w)
        (memoHoutST laws T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr stripL Or Ir (.table lab a b) ρ off
          σ.1) := by
  by_cases hst : isStripT stripL trLabel (CExpr.table (S := R₀.signature) lab a b) = true
  · exact tdHoutLS_eq_strip T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl
      tr trLabel hr (laws := laws) couponOutL code stripL Or Ir hst y off ρ σ
  · have hst' : isStripT stripL trLabel (CExpr.table (S := R₀.signature) lab a b) = false := by simpa using hst
    rw [tdHoutLS_of_not T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws couponOut cl tr
      trLabel hr (laws := laws) couponOutL code stripL Or Ir hst',
      memoHoutST_of_not T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL Or Ir hst' ρ off
        σ.1]
    rfl

include houtP hunlo in
/-- **The outputs of a table entry at four readings take one of the forms `TableOut4`** (Lemma 14.37;
as `keyedAt_memoHoutS_table` and the strip case of `keyedAt_tdHoutLS`), on inputs keyed
jointly at some lift with the untyped letters of the input word of the entry, when the coupons output words with the
untyped output letters and letters depending only on those of their inputs, the new currents of the transports have
the permutation `1`, and the four readings take the same branches: the slot labels of
the typed image at the four oracle values are all defined or none is, a transport reads four references to one node
in one orientation with selected new currents of the same letters or no reference, and a strip reads four pairs of
runs keyed jointly at the ends of its output, with the letters of the output word at the first reading, or no pair. -/
theorem tableOut4_memoHoutST (Or Ir : Fin 4 → ℕ → DecoSel RT RT.Perms) (hO : ∀ w off, NoDupRef (Or w off))
    (hcl : ∀ (Y : Word) (N : ℕ), T.σ (untyped (cl (trW tr Y N))) = 1)
    (hcU : ∀ k g (su : SelWord RT), su.letters.map untyped = (RT.signature.input k).map untyped →
      (couponOut k g su).letters.map untyped = (RT.signature.output k).map untyped)
    (hc_l : ∀ k g g' (su su' : SelWord RT), su.letters = su'.letters →
      su.letters.map untyped = (RT.signature.input k).map untyped →
        (couponOut k g su).letters = (couponOut k g' su').letters)
    (lab : ℕ) (a b : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.table lab a b) = some (E, ps)) (ρ : H) (off : ℕ)
    (σ : Fin 4 → DecoSel RT RT.Perms) {l₀ : H}
    (hP : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l₀ (fun w => pruneSel PT (σ w)))
    (hin : (SelWord.letters (DecoSel.den PT (DT 0) (σ 0))).map untyped = (portWordAt ws a).map lo₀)
    (hkf : ∀ e (hU : Expr.Untwisted T.σ e), table₀ lab (portWordAt ws a) (portWordAt ws b) = some e → ∀ w,
      (slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
        (selTurns hr (DecoSel.den PT (DT w) (Or w off)))).isSome =
      (slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
        (selTurns hr (DecoSel.den PT (DT 0) (Or 0 off)))).isSome)
    (htr : lab = trLabel → (∃ i fb, (∀ w, ∃ g, Ir w off = .ref i g fb) ∧ ∀ w,
        SelWord.letters (slotSel (trCurT T lo tl P cl tr i fb) (selTurns hr (DecoSel.den PT (DT w) (Or w off)))) =
          SelWord.letters (slotSel (trCurT T lo tl P cl tr i fb) (selTurns hr (DecoSel.den PT (DT 0) (Or 0 off))))) ∨
      ∀ w i g fb, Ir w off ≠ .ref i g fb)
    (hstrip : isStripT stripL trLabel (CExpr.table (S := R₀.signature) lab a b) = true →
      (∃ x z : Fin 4 → DecoSel RT RT.Perms, (∀ w, Or w off = .cat (x w) (z w)) ∧
        Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (outP (.table lab a b)) ρ)
          (fun w => pruneSel PT (x w)) ∧
        Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
          (permLift (selPerm T untyped (DecoSel.den PT (DT 0) (z 0))) ρ) (fun w => pruneSel PT (z w))) ∨
      ∀ w x z, Or w off ≠ .cat x z)
    (hout0 : (untypeSel readers untyped hun (DecoSel.den PT (DT 0) (memoHoutST laws T PT (DT 0) I lo₀ table₀ ws
      couponOut cl tr trLabel hr stripL (Or 0) (Ir 0) (.table lab a b) ρ off (σ 0)))).map Sigma.fst = E.2.1) :
    TableOut4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
      (fun w => memoHoutST laws T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr stripL (Or w) (Ir w)
        (.table lab a b) ρ off (σ w)) σ (permLift (outP (.table lab a b)) ρ) := by
  have hlet : ∀ w, SelWord.letters (DecoSel.den PT (DT w) (σ w)) =
      SelWord.letters (DecoSel.den PT (DT 0) (σ 0)) := fun w => by
    have h := Par4.letters_eq lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hP w
    rwa [den_pruneSel, den_pruneSel] at h
  by_cases hst : isStripT stripL trLabel (CExpr.table (S := R₀.signature) lab a b) = true
  · have hm : ∀ w, memoHoutST laws T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr stripL (Or w) (Ir w)
        (.table lab a b) ρ off (σ w) = kfOutST laws T PT (DT w) I lo₀ table₀ couponOut lab (portWordAt ws a)
          (portWordAt ws b) ρ (selTurns hr (DecoSel.den PT (DT w) (Or w off))) (Or w off) (σ w) := fun w => by
      unfold memoHoutST
      exact ite_eq_left hst
    cases he : table₀ lab (portWordAt ws a) (portWordAt ws b) with
    | none =>
        refine _root_.Or.inl fun w => ?_
        dsimp only
        rw [hm w]
        unfold kfOutST
        simp only [he]
    | some e =>
        by_cases hU : Expr.Untwisted T.σ e
        · cases h0 : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
              (selTurns hr (DecoSel.den PT (DT 0) (Or 0 off))) with
          | none =>
              refine _root_.Or.inl fun w => ?_
              have hn : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
                  (selTurns hr (DecoSel.den PT (DT w) (Or w off))) = none := by
                have h' := hkf e hU he w
                simpa [h0] using h'
              dsimp only
              rw [hm w]
              unfold kfOutST
              simp only [he, hU, ↓reduceDIte, hn]
          | some ℓ₀ =>
              have hs : ∀ w, ∃ ℓ, slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
                  (selTurns hr (DecoSel.den PT (DT w) (Or w off))) = some ℓ := fun w => by
                have h' := hkf e hU he w
                exact Option.isSome_iff_exists.mp (by simpa [h0] using h')
              choose ℓ hℓ using hs
              obtain ⟨sv, hsv⟩ : ∃ sv : Fin 4 → SelWord RT, ∀ w, sv w = outSel couponOut
                  (LiftedLetters.typedImage I ρ e hU) (ℓ w) (DecoSel.den PT (DT w) (σ w)) := ⟨_, fun _ => rfl⟩
              have hk : ∀ w, memoHoutST laws T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr stripL (Or w)
                  (Ir w) (.table lab a b) ρ off (σ w) = stripOutT PT (Or w off) (sv w) := fun w => by
                rw [hm w, hsv w]
                unfold kfOutST
                simp only [he, hU, ↓reduceDIte, hℓ w]
                rfl
              have hsvl : ∀ w, SelWord.letters (sv w) = SelWord.letters (sv 0) := fun w => by
                rw [hsv w, hsv 0]
                exact (letters_outSel_congr untyped hcU hc_l _ _ _ _ _ (hlet w)
                  (by rw [hlet w, hin, map_un_word T untyped hunlo])).1
              rcases hstrip hst with ⟨x, z, hxz, hx, hz⟩ | hnc
              · have hnd : ∀ w, NoDupRef (x w) ∧ NoDupRef (z w) := fun w => by
                  have h' := hO w off
                  rw [hxz w] at h'
                  exact h'
                have hlx : ∀ w, DecoSel.len PT (x w) = DecoSel.len PT (x 0) := fun w => by
                  have h' := Par4.len_eq lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hx w
                  rwa [len_pruneSel, len_pruneSel] at h'
                have hlz : ∀ w, DecoSel.len PT (z w) = DecoSel.len PT (z 0) := fun w => by
                  have h' := Par4.len_eq lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hz w
                  rwa [len_pruneSel, len_pruneSel] at h'
                obtain ⟨mid, hmid⟩ : ∃ mid : Fin 4 → SelWord RT, ∀ w, mid w = ((sv w).drop (DecoSel.len PT (x w))).take
                    ((sv w).length - DecoSel.len PT (x w) - DecoSel.len PT (z w)) := ⟨_, fun _ => rfl⟩
                have hmidl : ∀ w, SelWord.letters (mid w) = SelWord.letters (mid 0) := fun w => by
                  have hl' : (sv w).length = (sv 0).length := by
                    have h' := congrArg List.length (hsvl w)
                    simpa [SelWord.letters] using h'
                  rw [hmid w, hmid 0, hlx w, hlz w, hl']
                  simp only [SelWord.letters, List.map_take, List.map_drop]
                  exact congrArg (fun t => (t.drop (DecoSel.len PT (x 0))).take
                    ((sv 0).length - DecoSel.len PT (x 0) - DecoSel.len PT (z 0))) (hsvl w)
                have hout4 : ∀ w, memoHoutST laws T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr stripL (Or w)
                    (Ir w) (.table lab a b) ρ off (σ w) = .cat (x w) (.cat (.lit (mid w)) (z w)) := fun w => by
                  rw [hk w, hxz w, hmid w]
                  rfl
                refine _root_.Or.inr (_root_.Or.inr (_root_.Or.inr ⟨x, z, mid, hnd, hx, hmidl, ?_, hout4⟩))
                have hdl : DecoSel.den PT (DT 0) (DecoSel.lit (mid 0)) = mid 0 := rfl
                have hw : wordPerm T.σ E.2.1 = selPerm T untyped (DecoSel.den PT (DT 0) (z 0)) *
                    (selPerm T untyped (mid 0) * selPerm T untyped (DecoSel.den PT (DT 0) (x 0))) := by
                  rw [← hout0, ← selPerm_eq_map T readers untyped hun, hout4 0, DecoSel.den_cat, DecoSel.den_cat,
                    selPerm_append, selPerm_append, mul_assoc, hdl]
                have hl₂ : selPerm T untyped (mid 0) * (selPerm T untyped (DecoSel.den PT (DT 0) (x 0)) *
                    permLift (outP (.table lab a b)) ρ) =
                    permLift (selPerm T untyped (DecoSel.den PT (DT 0) (z 0))) ρ := by
                  rw [houtP _ hE, hw]
                  simp only [permLift]
                  group
                rw [hl₂]
                exact hz
              · refine _root_.Or.inr (_root_.Or.inl ⟨sv, hsvl, fun w => ?_⟩)
                dsimp only
                rw [hk w]
                cases h' : Or w off with
                | cat x' z' => exact absurd h' (hnc w x' z')
                | lit _ => rfl
                | ref _ _ _ => rfl
                | dupRef _ _ _ _ => rfl
        · refine _root_.Or.inl fun w => ?_
          dsimp only
          rw [hm w]
          unfold kfOutST
          simp only [he, hU, ↓reduceDIte]
  · have hst' : isStripT stripL trLabel (CExpr.table (S := R₀.signature) lab a b) = false := by simpa using hst
    have hm : ∀ w, memoHoutST laws T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr stripL (Or w) (Ir w)
        (.table lab a b) ρ off (σ w) = memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT (DT w) couponOut cl tr trLabel
          hr (Or w) (Ir w) (.table lab a b) ρ off (σ w) := fun w =>
      memoHoutST_of_not T PT (DT w) I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL (Or w) (Ir w)
        hst' ρ off (σ w)
    by_cases htl : lab = trLabel
    · rcases htr htl with ⟨i, fb, hI, hsl⟩ | hno
      · choose g hg using hI
        refine _root_.Or.inr (_root_.Or.inr (_root_.Or.inl ⟨fun w => slotSel (trCurT T lo tl P cl tr i fb)
          (selTurns hr (DecoSel.den PT (DT w) (Or w off))), (pw (eraseDecorated PT) i (!fb)).dropLast.length, hsl,
          selPerm_slotSel untyped (c := trCurT T lo tl P cl tr i fb) (hcl _ _) _, fun w => ?_⟩))
        dsimp only
        rw [hm w]
        show (if lab = trLabel then _ else _ : (decoAlg PT (DT w)).Sel) = _
        rw [ite_eq_left htl, hg w]
        rfl
      · refine _root_.Or.inl fun w => ?_
        dsimp only
        rw [hm w]
        show (if lab = trLabel then _ else _ : (decoAlg PT (DT w)).Sel) = _
        rw [ite_eq_left htl]
        cases h' : Ir w off with
        | ref i g fb => exact absurd h' (hno w i g fb)
        | lit _ => rfl
        | cat _ _ => rfl
        | dupRef _ _ _ _ => rfl
    · have hk : ∀ w, memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT (DT w) couponOut cl tr trLabel hr (Or w) (Ir w)
          (.table lab a b) ρ off (σ w) = kfOutT laws T I lo₀ table₀ PT (DT w) couponOut lab (portWordAt ws a)
            (portWordAt ws b) ρ (selTurns hr (DecoSel.den PT (DT w) (Or w off))) (σ w) := fun w => by
        show (if lab = trLabel then _ else _ : (decoAlg PT (DT w)).Sel) = _
        exact ite_eq_right htl
      cases he : table₀ lab (portWordAt ws a) (portWordAt ws b) with
      | none =>
          refine _root_.Or.inl fun w => ?_
          dsimp only
          rw [hm w, hk w]
          unfold kfOutT
          simp only [he]
      | some e =>
          by_cases hU : Expr.Untwisted T.σ e
          · cases h0 : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
                (selTurns hr (DecoSel.den PT (DT 0) (Or 0 off))) with
            | none =>
                refine _root_.Or.inl fun w => ?_
                have hn : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
                    (selTurns hr (DecoSel.den PT (DT w) (Or w off))) = none := by
                  have h' := hkf e hU he w
                  simpa [h0] using h'
                dsimp only
                rw [hm w, hk w]
                unfold kfOutT
                simp only [he, hU, ↓reduceDIte, hn]
            | some ℓ₀ =>
                have hs : ∀ w, ∃ ℓ, slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
                    (selTurns hr (DecoSel.den PT (DT w) (Or w off))) = some ℓ := fun w => by
                  have h' := hkf e hU he w
                  exact Option.isSome_iff_exists.mp (by simpa [h0] using h')
                choose ℓ hℓ using hs
                refine _root_.Or.inr (_root_.Or.inl ⟨fun w => outSel couponOut (LiftedLetters.typedImage I ρ e hU) (ℓ w)
                  (DecoSel.den PT (DT w) (σ w)), fun w => (letters_outSel_congr untyped hcU hc_l _ _ _ _ _ (hlet w)
                    (by rw [hlet w, hin, map_un_word T untyped hunlo])).1, fun w => ?_⟩)
                dsimp only
                rw [hm w, hk w]
                unfold kfOutT
                simp only [he, hU, ↓reduceDIte, hℓ w]
                rfl
          · refine _root_.Or.inl fun w => ?_
            dsimp only
            rw [hm w, hk w]
            unfold kfOutT
            simp only [he, hU, ↓reduceDIte]

include hun hpos hlo hdual hsd hmate hκ hΓ hpvr hpv4 hinj hunlo hinP houtP hleafU in
/-- **The pruned outputs of a leaf at four readings are keyed jointly** (Lemmas 13.25, 14.36 and 14.37; as
`keyedAt_tdHoutLS`), when the four readings take the same branches at
the table entries (`tableOut4_memoHoutST`): the explicit words of an occurrence, a reader and a layer of readers have
the letters of their output words; an identity outputs its input, a read cup its oracle value, a read cap the empty
word, a table entry its input, explicit words, the new current of a transport followed by a prefix of its input, or a
strip kept on the two runs of its oracle value. -/
theorem par4_tdHoutLS [RT.PrincipalReaders]
    (Or Ir : Fin 4 → ℕ → DecoSel RT RT.Perms) (hO : ∀ w off, NoDupRef (Or w off))
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hcl : ∀ (Y : Word) (N : ℕ), T.σ (untyped (cl (trW tr Y N))) = 1)
    (hcU : ∀ k g (su : SelWord RT), su.letters.map untyped = (RT.signature.input k).map untyped →
      (couponOut k g su).letters.map untyped = (RT.signature.output k).map untyped)
    (hc_l : ∀ k g g' (su su' : SelWord RT), su.letters = su'.letters →
      su.letters.map untyped = (RT.signature.input k).map untyped →
        (couponOut k g su).letters = (couponOut k g' su').letters)
    (s : CExpr R₀.signature) (hs : IsLeafC s) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws s = some (E, ps)) (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
    (σ : (w : Fin 4) → (AL4 w).Sel) (hσ : ∀ w, ((AL4 w).den (σ w)).map Sigma.fst = E.1)
    (hreadU : ∀ a, s = .read a → ∀ w, ∃ t : Fin d, (y w).head? = some t ∧ t.val < readers a)
    (hselU : ∀ ls, s = .select ls → ∀ w, ∃ ℓ, readsLabelsL R₀.signature RT.Perms readers ls (y w) = some ℓ)
    (hcup : ∀ q', s = .cup q' →
      Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (outP s) ρ) (fun w => pruneSel PT (Or w off)))
    (hEin : ∀ lab a b, s = .table lab a b → E.1 = (portWordAt ws a).map lo₀)
    (hkf : ∀ lab a b, s = .table lab a b → ∀ e (hU : Expr.Untwisted T.σ e),
      table₀ lab (portWordAt ws a) (portWordAt ws b) = some e → ∀ w,
        (slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
          (selTurns hr (DecoSel.den PT (DT w) (Or w off)))).isSome =
        (slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
          (selTurns hr (DecoSel.den PT (DT 0) (Or 0 off)))).isSome)
    (htr : ∀ lab a b, s = .table lab a b → lab = trLabel → (∃ i fb, (∀ w, ∃ g, Ir w off = .ref i g fb) ∧ ∀ w,
        SelWord.letters (slotSel (trCurT T lo tl P cl tr i fb) (selTurns hr (DecoSel.den PT (DT w) (Or w off)))) =
          SelWord.letters (slotSel (trCurT T lo tl P cl tr i fb) (selTurns hr (DecoSel.den PT (DT 0) (Or 0 off))))) ∨
      ∀ w i g fb, Ir w off ≠ .ref i g fb)
    (hstrip : isStripT stripL trLabel s = true →
      (∃ x z : Fin 4 → DecoSel RT RT.Perms, (∀ w, Or w off = .cat (x w) (z w)) ∧
        Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (outP s) ρ) (fun w => pruneSel PT (x w)) ∧
        Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
          (permLift (selPerm T untyped (DecoSel.den PT (DT 0) (z 0))) ρ) (fun w => pruneSel PT (z w))) ∨
      ∀ w x z, Or w off ≠ .cat x z)
    (hout0 : ((AL4 0).den (tdHoutLS T readers hreaders untyped hun act PT (DT 0) hunlo hS (HC 0) I lo₀ table₀ ws
      couponOut cl tr trLabel hr (laws := laws) couponOutL code stripL (Or 0) (Ir 0) s (y 0) off ρ (σ 0))).map
        Sigma.fst = E.2.1)
    (hP : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (inProgram s) ρ)
      (fun w => pruneSel PT (σ w).1)) :
    Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (outP s) ρ)
      (fun w => pruneSel PT (tdHoutLS T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws
        couponOut cl tr trLabel hr (laws := laws) couponOutL code stripL (Or w) (Ir w) s (y w) off ρ (σ w)).1) := by
  refine par4_tdHoutLS_of_tableOut4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun hlo hdual hmate hunlo
    hpos hsd hκ hΓ hpvr hpv4 hinj hS I lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code stripL inProgram outP hinP
    houtP hleafU Or Ir hO couponLetters s hs hE y off ρ σ hσ hreadU hselU hcup (fun lab a b hs' => ?_) hP
  subst hs'
  rw [tdHoutLS_table lo tl loT hτ P pv D₀ untyped hcount κ hun hlo hdual hmate hunlo hS I lo₀ table₀ ws couponOut cl tr
      trLabel hr couponOutL code stripL 0 (Or 0) (Ir 0) lab a b (y 0) off ρ (σ 0),
    toAL_of_noDupRef T readers hreaders untyped hun act PT (DT 0) hunlo hS (HC 0)
      (noDupRef_memoHoutST T PT (DT 0) I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL (Or 0) (Ir 0)
        (hO 0) _ ρ off (σ 0).1 (σ 0).2)] at hout0
  have hin : (SelWord.letters (DecoSel.den PT (DT 0) (σ 0).1)).map untyped = (portWordAt ws a).map lo₀ := by
    rw [← letters_untypeSel readers untyped hun]
    exact (hσ 0).trans (hEin lab a b rfl)
  exact tableOut4_memoHoutST lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun hunlo I lo₀ table₀ ws couponOut
    cl tr trLabel hr stripL outP houtP Or Ir hO hcl hcU hc_l lab a b hE ρ off (fun w => (σ w).1) hP hin (hkf lab a b rfl)
    (htr lab a b rfl) hstrip hout0

end Leaves

end SymPlGH.Record.Direct
