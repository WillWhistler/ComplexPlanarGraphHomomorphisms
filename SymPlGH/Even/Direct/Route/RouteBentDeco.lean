module

public import SymPlGH.Even.Direct.Route.RouteBentRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTrStripEntry
public import SymPlGH.Even.Direct.CupDiagDatum

/-!
# The strip selections of the bent transport of the walk

For Lemma 14.37: the mirror of a selected word and the selected words of the decorated program (Lemma 14.34),
read at the lifts (Lemma 14.24).

At a transport node of the decorated program, the node `(i, fb)` carrying the input of the transport, the genuine dual
of the node without its first letter is the mirror of the travelling part of the selected input
(`den_tail_eq_mirSel`): the genuine dual reads the travelling part from the right, every letter carried to its dual,
and a reading that gives a dual letter the slot of the letter carries the selected letter to the dual letter at the
same slot (`curSel_eq_of`). So the strip selection that the bent transport of the walk reads off, the genuine dual
without its first letter, the selected letter of the bounded read and the travelling part of the input, is the mirror of
the travelling part of the selected input followed by the selected output.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (DecoProgram DecoLetter Letter Word dualLetter eraseDecorated)

section Mirror

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A selected letter carried to the letter of a selected letter with its slot number is that selected letter.** -/
theorem curSel_eq_of {c : Fin R.letters} {x y : Σ a : Fin R.letters, Fin (R.readerCount a)} (hc : y.1 = c)
    (hv : (y.2 : ℕ) = x.2) : curSel c x = y := by
  obtain ⟨a, t⟩ := y
  dsimp only at hc hv
  subst hc
  have h : x.2.val < R.readerCount a := hv ▸ t.isLt
  simp only [curSel, h, dite_true]
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hv.symm))

variable (P : DecoProgram) (D : DecoReading R)

/-- The letters of the decorated word are the bent word followed by the strand. -/
theorem decoWordAt_map_fst {i : ℕ} {fb : Bool} {Y : Word} {N : ℕ}
    (hpw : pw (eraseDecorated P) i (!fb) = Y ++ [(N, false)]) :
    (decoWordAt P i fb).map Prod.fst = Y ++ [(N, false)] := by
  rw [← hpw, pw_erase, Bool.not_not]

/-- **The genuine dual of a transport node without its first letter is the mirror of the travelling part of its
selected word** (Section 14), when the reading gives a dual letter the slot of the letter and reads the letters by
`lo'`: the node `(i, fb)` spells the travelling word `Y` followed by the current. -/
theorem den_tail_eq_mirSel (lo' : Letter → Fin R.letters)
    (hDs : ∀ g t, ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2) (hDlo : ∀ x, D.lo x = lo' x)
    (i : ℕ) (g : R.Perms) (fb : Bool) (Y : Word) (N : ℕ)
    (hpw : pw (eraseDecorated P) i (!fb) = Y ++ [(N, false)]) :
    (DecoSel.den P D (.ref i g (!fb))).tail = mirSel lo' Y ((DecoSel.den P D (.ref i g fb)).take Y.length) := by
  have hw := decoWordAt_map_fst P hpw
  have hlen : (decoWordAt P i fb).length = Y.length + 1 := by
    have h := congrArg List.length hw
    simpa using h
  have hlet : ∀ k (hk : k < Y.length), ((decoWordAt P i fb)[k]'(by omega)).1 = Y[k] := by
    intro k hk
    have h := congrArg (fun w : Word => w[k]?) hw
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show k < (decoWordAt P i fb).length by omega),
      Option.map_some, List.getElem?_append_left hk, List.getElem?_eq_getElem hk, Option.some.injEq] at h
    exact h
  have key : ∀ k (hk : k < Y.length),
      D.selOf g (DecoLetter.dual ((decoWordAt P i fb)[k]'(by omega))) =
        curSel (lo' (dualLetter Y[k])) (D.selOf g ((decoWordAt P i fb)[k]'(by omega))) := by
    intro k hk
    refine (curSel_eq_of ?_ (hDs g _)).symm
    show D.lo (dualLetter ((decoWordAt P i fb)[k]'(by omega)).1) = lo' (dualLetter Y[k])
    rw [hlet k hk, hDlo]
  rw [DecoSel.den_ref, DecoSel.den_ref, SymPlGH.Record.Direct.decoWordAt_not (P := P)]
  apply List.ext_getElem
  · simp [mirSel, hlen]
  · intro j h₁ h₂
    have hj : j < Y.length := by simp [hlen] at h₁; omega
    simp only [List.getElem_tail, List.getElem_map, List.getElem_reverse, mirSel, List.getElem_zipWith,
      List.getElem_take, List.length_take, List.length_map]
    have e1 : (decoWordAt P i fb).length - 1 - (j + 1) = Y.length - 1 - j := by omega
    have e2 : min Y.length (decoWordAt P i fb).length - 1 - j = Y.length - 1 - j := by omega
    simp only [e1, e2]
    exact key _ (by omega)

/-- **The travelling part of the selected word of a transport node reads the travelling word.** -/
theorem letters_take_den (lo' : Letter → Fin R.letters) (hDlo : ∀ x, D.lo x = lo' x) {i : ℕ} (g : R.Perms)
    {fb : Bool} {Y : Word} {N : ℕ} (hpw : pw (eraseDecorated P) i (!fb) = Y ++ [(N, false)]) :
    SelWord.letters ((DecoSel.den P D (.ref i g fb)).take Y.length) = Y.map lo' := by
  have hw := decoWordAt_map_fst P hpw
  rw [SelWord.letters_take, DecoSel.den_ref]
  change (((decoWordAt P i fb).map (D.selOf g)).map Sigma.fst).take Y.length = _
  rw [List.map_map, show (Sigma.fst ∘ D.selOf g) = D.lo ∘ Prod.fst from rfl, ← List.map_map, hw, List.map_append,
    List.take_left' (by simp)]
  exact List.map_congr_left fun x _ => hDlo x

/-- The genuine dual without its first letter has the length of the travelling word. -/
theorem length_tail_den (i : ℕ) (g : R.Perms) (fb : Bool) :
    (DecoSel.den P D (.ref i g (!fb))).tail.length = ((pw (eraseDecorated P) i (!fb)).dropLast).length := by
  simp [List.length_tail, length_den_ref, List.length_dropLast, length_pw_erase]

end Mirror

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn)

/-! ## The strip selections at the transport nodes of the route -/

section Words

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (P' : DecoProgram) (i : ℕ) (fb : Bool) {Q' : Letter → Prop} {E : Σ u v, OExpr (TD.datum f conj).signature u v}

omit [StarRing L.K] in
/-- **A typed letter has the sort of its dual.** -/
theorem letterSort_lo_dual (y : Letter) :
    (TD.datum f conj).letterSort (TD.lo (dualLetter y)) = (TD.datum f conj).letterSort (TD.lo y) := by
  rw [TD.lo_dual]
  exact (TD.letterSort_dual (TD.lo y)).symm

/-- The port word of a transport node is its travelling word followed by its current. -/
theorem pw_snoc_of_transportNodeT
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E) :
    pw (eraseDecorated P') i (!fb) =
      (pw (eraseDecorated P') i (!fb)).dropLast ++ [(lastCur (pw (eraseDecorated P') i (!fb)), false)] := by
  obtain ⟨Y, N, hpwt, -⟩ := hT
  rw [hpwt, List.dropLast_concat, lastCur_snoc]

/-- **The typed letters of the travelling word of a transport node and of its dual word are the letters of the
transport** (the cap of the travelling word against its dual word). -/
theorem words_of_transportNodeT
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E) :
    (pw (eraseDecorated P') i (!fb)).dropLast.map TD.lo =
        foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))) ∧
      (WordNode.dualWord (pw (eraseDecorated P') i (!fb)).dropLast).map TD.lo =
        foldDual (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))) := by
  obtain ⟨Y, N, hpwt, -, -, hcapE⟩ := hT
  have hY : (pw (eraseDecorated P') i (!fb)).dropLast = Y := by rw [hpwt, List.dropLast_concat]
  have hN : lastCur (pw (eraseDecorated P') i (!fb)) = N := by rw [hpwt, lastCur_snoc]
  rw [hY, hN]
  have hw : (WordNode.dualWord (WordNode.dualWord Y) ++ WordNode.dualWord Y).map TD.lo =
      foldWord (stateLoT TD s) (stateTrT κ s cur m₀) Y N ++ foldDual (stateLoT TD s) (stateTrT κ s cur m₀) Y N :=
    congrArg Sigma.fst hcapE
  rw [dualWord_dualWord, List.map_append] at hw
  exact List.append_inj hw (by rw [List.length_map, length_foldWord (stateLoT TD s) (stateTrT κ s cur m₀) _ _])

variable (Dr : DecoReading (TD.datum f conj))

/-- **The letters of the genuine dual of a transport node without its first letter** are the dual letters of the
transport (Section 14). -/
theorem letters_tail_den_route
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E)
    (hDs : ∀ g t, ((Dr.selOf g (DecoLetter.dual t)).2 : ℕ) = (Dr.selOf g t).2) (hDlo : ∀ x, Dr.lo x = TD.lo x)
    (g : (TD.datum f conj).Perms) :
    SelWord.letters (DecoSel.den P' Dr (.ref i g (!fb))).tail =
      foldDual (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb))) := by
  have hpw := pw_snoc_of_transportNodeT TD H s hTC f conj hcs hct hm₀ mate P' i fb hT
  rw [den_tail_eq_mirSel P' Dr TD.lo hDs hDlo i g fb _ _ hpw]
  refine (letters_mirSel _ (fun y _ => congrArg (TD.datum f conj).slots (letterSort_lo_dual TD f conj y)) _
    (letters_take_den P' Dr TD.lo hDlo g hpw)).trans ?_
  exact (words_of_transportNodeT TD H s hTC f conj hcs hct hm₀ mate P' i fb hT).2

/-- **The letters of the output of a transport node**: the selected letter of the bounded read at the new current,
then the travelling part of the input. -/
theorem letters_out_den_route
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E)
    (hDlo : ∀ x, Dr.lo x = TD.lo x) (g : (TD.datum f conj).Perms)
    (m : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
    (hm : m.1 = stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb))))) :
    SelWord.letters (m :: (DecoSel.den P' Dr (.ref i g fb)).dropLast) =
      stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb)))) ::
        foldWord (stateLoT TD s) (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
          (lastCur (pw (eraseDecorated P') i (!fb))) := by
  have hpw := pw_snoc_of_transportNodeT TD H s hTC f conj hcs hct hm₀ mate P' i fb hT
  have hlen : (DecoSel.den P' Dr (.ref i g fb)).length = (pw (eraseDecorated P') i (!fb)).dropLast.length + 1 := by
    rw [length_den_ref, ← length_pw_erase (P := P') i (!fb)]
    conv_lhs => rw [hpw]
    simp
  have hdl : (DecoSel.den P' Dr (.ref i g fb)).dropLast =
      (DecoSel.den P' Dr (.ref i g fb)).take (pw (eraseDecorated P') i (!fb)).dropLast.length := by
    rw [List.dropLast_eq_take, hlen, Nat.add_sub_cancel]
  change m.1 :: SelWord.letters (DecoSel.den P' Dr (.ref i g fb)).dropLast = _
  rw [hm, hdl, letters_take_den P' Dr TD.lo hDlo g hpw]
  exact congrArg _ (words_of_transportNodeT TD H s hTC f conj hcs hct hm₀ mate P' i fb hT).1

/-- **The strip selection of the bent transport spells the output word of the bent strip.** -/
theorem letters_stripSel_route
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E)
    (hDs : ∀ g t, ((Dr.selOf g (DecoLetter.dual t)).2 : ℕ) = (Dr.selOf g t).2) (hDlo : ∀ x, Dr.lo x = TD.lo x)
    (g : (TD.datum f conj).Perms) (m : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
    (hm : m.1 = stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb))))) :
    SelWord.letters ((DecoSel.den P' Dr (.ref i g (!fb))).tail ++ m :: (DecoSel.den P' Dr (.ref i g fb)).dropLast) =
      PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
        (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) ((pw (eraseDecorated P') i (!fb)).dropLast).reverse
        (lastCur (pw (eraseDecorated P') i (!fb)))
        [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) ((pw (eraseDecorated P') i (!fb)).dropLast).reverse
          (lastCur (pw (eraseDecorated P') i (!fb))))] := by
  rw [SelWord.letters_append, letters_tail_den_route TD H s hTC f conj hcs hct hm₀ mate P' i fb Dr hT hDs hDlo g,
    letters_out_den_route TD H s hTC f conj hcs hct hm₀ mate P' i fb Dr hT hDlo g m hm]
  exact (trNest_words (R := TD.datum f conj) (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) _ _).symm

end Words

/-! ## The rows of the bent strip of a transport visit at the decorated strip selections -/

section Deco

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)
  (laws : (TD.datum f conj).Laws) {q : ℕ} (CL : RecordCodeLegs (TD.datum f conj) laws q)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms)
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val) {N : ℕ}
  (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (un : Fin (TD.datum f conj).letters → Fin (2 * κ.names.length))
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)
  (ET : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (dl : ℕ)
  (clP : Program ℕ (Fin (TD.datum f conj).letters) NB (finBitEncoding (TD.datum f conj).letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × (TD.datum f conj).Perms) P.LEntry
    (prodBitEncoding letterBits (prodBitEncoding NB permsBits)) (plBits P LB))
  (idEP : Program ((Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) ×
    (TD.datum f conj).Perms × Fin M.blocks) P.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits P LB))
  (s₀ : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (WG WI : ℕ)

include hI hunlo in
/-- **The rows of the bent strip of a transport visit of the walk at the strip selections of the bent transport**
(Lemmas 14.36 and 14.37 at the lifts; Lemma 14.24): `transportStripRows_route`
with the strip entries the probe entries of the bent transport of the walk at the environments `x z` of the frames
(`tbStripEntryP`), at the key `(i, g z, fb)` of the decorated input word and the selected letter `m z` of the bounded
read, and the strip selections those that the bent transport reads off: the genuine dual of the node without its first
letter, `m z` and the travelling part of the selected input.

The node is a transport node at the typed datum (`hT`, `transportNodeT_route`), the reading gives a dual letter the
slot of the letter and reads the typed letters (`hDs`, `hDlo`), and `m z` is at the new current. The selected input
`den (.ref i (g z) fb)` and the selected output `m z :: (den (.ref i (g z) fb)).dropLast` are, on the domain, the
selected words at lifts of the selections `tu z` and `tw z` read in the positions of the walk, whose codes combine
(`hpu`, `hpv`: the forms of `routeVisit_posCodeIn`, `routeVisit_posCodeOut`). -/
def transportStripRows_route_deco (hA : TwistLaws (TD.datum f conj) A act) (hact1 : ∀ g, act 1 g = g)
    (hmal : IsMalTsev op) (hcanon : ∀ m, cur m → canonName κ.names m = m) (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀)
    (l : Equiv.Perm V) (P' : DecoProgram) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (Y₀ ++ [(N₀, false)]) (leftLift (routeLifted TD f conj s).σ ((Y₀ ++ [(N₀, false)]).map C₀.lo) l))
    {Q' : Letter → Prop} {E : Σ u v, OExpr (TD.datum f conj).signature u v}
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E)
    (hFcup : ∀ N y, Forced (TD.datum f conj) laws (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate N y))
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws
      (stateTpT TD H s hTC f conj cur m₀ x M))
    (hY : ∀ y ∈ (pw (eraseDecorated P') i (!fb)).dropLast, Q y)
    {gateE : Letter → ℕ → (TD.datum f conj).Perms → P.LEntry}
    {idE : (Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) →
      (TD.datum f conj).Perms → Fin M.blocks → P.Entry}
    (hgateE : ∀ (y : Letter), Q y → ∀ (M' : ℕ) (h : (TD.datum f conj).Perms)
      (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M')),
      (TD.datum f conj).ConsistentNode laws
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M') ℓg →
      P.LRepresents (gateE y M' h)
        ([stateLoT TD s (stateTrT κ s cur m₀ y M') (dualLetter y)] ++
          ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M')] ++ [stateLoT TD s M' y]))
        (ML.lmat (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
          (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
          (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate) y M') ℓg h))
    (hidE : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
      (t : (TD.datum f conj).Perms) (c : Fin M.blocks),
      P.Represents (idE x t c) (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hlF : LineExpr M (transportFoldS (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
      (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb)))))
    (hcupY : ∀ st ∈ trSteps (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb))),
      LineExpr M (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate st.1 st.2))
    (hSB : PortNest.StripBank (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
      (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
      (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate)) ML P ((pw (eraseDecorated P') i (!fb)).dropLast).reverse
          (lastCur (pw (eraseDecorated P') i (!fb)))
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀
        (innerPort (stateTrT κ s cur m₀) ((pw (eraseDecorated P') i (!fb)).dropLast).reverse
          (lastCur (pw (eraseDecorated P') i (!fb))))]) 1)
    (Dr : (Fin N → Fin q) → DecoReading (TD.datum f conj))
    (hDs : ∀ z g t, (((Dr z).selOf g (DecoLetter.dual t)).2 : ℕ) = ((Dr z).selOf g t).2)
    (hDlo : ∀ z x, (Dr z).lo x = TD.lo x)
    (g : (Fin N → Fin q) → (TD.datum f conj).Perms)
    (m : (Fin N → Fin q) → Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
    (hm : ∀ z, (m z).1 = stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb)))))
    (x : (Fin N → Fin q) → LIn ET Gl dl) (lens : (Fin N → Fin q) → List ℕ)
    (vals : (Fin N → Fin q) → List (TD.datum f conj).Perms) (Ks : (Fin N → Fin q) → ℕ)
    (hCx : ∀ z, (x z).1.2.1.1.1 = (P', lens z, vals z)) (hFits : ∀ z, DCtx.Fits (P', lens z, vals z) (Dr z))
    (hsl : ∀ z j, (x z).1.2.1.1.2.1.getD j emptySlots = wordSlots (Ks z) (Dr z) (P'.word j)) (hks : ∀ z, 1 ≤ Ks z)
    (hnodes : ∀ z j, j < P'.length →
      ntAt (x z).1.2.1.1.2.2.1 j = sumTab Gl (wordSum (stateTrT κ s cur m₀) (Dr z) (P'.word j)))
    (hG : ∀ a N, N ∈ Gl → stateTrT κ s cur m₀ a N ∈ Gl)
    (hlast : ∀ a, a < P'.length → ∀ b, lastCur (pw (eraseDecorated P') a b) ∈ Gl)
    (htrP : ∀ a N, trProgram.run (a, N) = stateTrT κ s cur m₀ a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, P.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, P.pew LB.wt (idE s t c) ≤ WI)
    (hkey : ∀ z, (tbKeyProgram ET LB Gl dl).run (x z) = some (i, g z, fb))
    (hM : ∀ z, (tbMP ET LB Gl dl clP s₀).run (x z) = [m z])
    {hq : (TD.datum f conj).slotWidth ≤ q} (hCL : CL = RecordCodeLegs.ofSlots _ hq laws)
    (hD : PreservesRelation op D)
    {n' : ℕ} {H' : Type} [Group H'] (T' : LiftedLetters (TD.datum f conj) n' H') {S' : CouponSignature n'}
    {readers' : Fin n' → ℕ} (hreaders' : ∀ l a, (TD.datum f conj).readerCount (T'.lo l a) = readers' a)
    (hpos : ∀ a, 0 < readers' a)
    (u₁ : List (Fin n')) (l₁ : H') (tu : (Fin N → Fin q) → TSel readers')
    (hpu : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
        (TSel.orFirst hpos u₁ (tu fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos u₁ _))) j =
        op (posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
              (TSel.orFirst hpos u₁ (tu z₁)) (TSel.letters_orFirst hpos u₁ _))) j)
          (posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
              (TSel.orFirst hpos u₁ (tu z₂)) (TSel.letters_orFirst hpos u₁ _))) j)
          (posCode hq (T'.word u₁ l₁) (T'.posOfReads hreaders' u₁ l₁ (selReadsLabelsOn (S := S') u₁
              (TSel.orFirst hpos u₁ (tu z₃)) (TSel.letters_orFirst hpos u₁ _))) j))
    (hsu : ∀ z, D z → DecoSel.den P' (Dr z) (.ref i (g z) fb) =
      T'.selWord readers' hreaders' (TSel.orFirst hpos u₁ (tu z)) l₁)
    (u₂ : List (Fin n')) (l₂ : H') (tw : (Fin N → Fin q) → TSel readers')
    (hpv : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
        (TSel.orFirst hpos u₂ (tw fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos u₂ _))) j =
        op (posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
              (TSel.orFirst hpos u₂ (tw z₁)) (TSel.letters_orFirst hpos u₂ _))) j)
          (posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
              (TSel.orFirst hpos u₂ (tw z₂)) (TSel.letters_orFirst hpos u₂ _))) j)
          (posCode hq (T'.word u₂ l₂) (T'.posOfReads hreaders' u₂ l₂ (selReadsLabelsOn (S := S') u₂
              (TSel.orFirst hpos u₂ (tw z₃)) (TSel.letters_orFirst hpos u₂ _))) j))
    (hsv : ∀ z, D z → m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast =
      T'.selWord readers' hreaders' (TSel.orFirst hpos u₂ (tw z)) l₂) :
    TransportStripRows TD f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l
      (fun col => (routeLifted TD f conj s).Reached M l col)
      (fun col z => (tbStripEntryP ET LB Gl dl P clP trProgram gateEP idEP s₀ WG WI col).run (x z))
      (fun col z => ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb))))
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _
          (forced_routeStripNest TD H s hTC f conj hcs hct hm₀ mate hFcup natural _ _ hY)) 1
        ((DecoSel.den P' (Dr z) (.ref i (g z) (!fb))).tail ++ m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast)
        (letters_stripSel_route TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (hDs z) (hDlo z) (g z) (m z)
          (hm z)) col) :=
  transportStripRows_route TD H s hTC f conj hcs hct hm₀ mate I hI laws CL A act readers hreaders code hr K ML P D op
    un hun hunlo hA hact1 hmal hcanon Y₀ hN₀ l P' i fb hpw hFcup natural hY hgateE hidE hlF hcupY hSB
    (fun z => (DecoSel.den P' (Dr z) (.ref i (g z) (!fb))).tail)
    (fun z => m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast)
    (fun z => letters_tail_den_route TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (hDs z) (hDlo z) (g z))
    (fun z => letters_out_den_route TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (hDlo z) (g z) (m z) (hm z))
    (fun z => letters_stripSel_route TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (hDs z) (hDlo z) (g z)
      (m z) (hm z))
    (fun col z => (tbStripEntryP ET LB Gl dl P clP trProgram gateEP idEP s₀ WG WI col).run (x z))
    (fun col z _ _ => tbStripEntryP_run_bentStripE (x z) (hCx z) (hFits z) (hsl z) (hks z) (hnodes z) hG hlast htrP
      hgate hid hGw hIw (hkey z) (hM z) (length_tail_den P' (Dr z) i (g z) fb) col)
    hCL hD (fun z => DecoSel.den P' (Dr z) (.ref i (g z) fb))
    (fun z => m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast)
    (fun z => letters_take_den P' (Dr z) TD.lo (hDlo z) (g z)
      (pw_snoc_of_transportNodeT TD H s hTC f conj hcs hct hm₀ mate P' i fb hT))
    (fun y _ => letterSort_lo_dual TD f conj y)
    (slotsCombine_congr_on hD (fun z hz => (hsu z hz).symm)
      (T'.slotsCombine_orFirst hreaders' hq op D hpos u₁ l₁ tu hpu))
    (slotsCombine_congr_on hD (fun z hz => (hsv z hz).symm)
      (T'.slotsCombine_orFirst hreaders' hq op D hpos u₂ l₂ tw hpv))
    (fun z _ => congrArg (· ++ m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast)
      (den_tail_eq_mirSel P' (Dr z) TD.lo (hDs z) (hDlo z) i (g z) fb _ _
        (pw_snoc_of_transportNodeT TD H s hTC f conj hcs hct hm₀ mate P' i fb hT)))

end Deco

end SymPlGH.Record.Direct
