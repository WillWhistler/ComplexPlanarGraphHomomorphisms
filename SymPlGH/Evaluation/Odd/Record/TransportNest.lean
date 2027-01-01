module

public import SymPlGH.Evaluation.Odd.Record.TransportGate
public import SymPlGH.Evaluation.Odd.Record.TransportBend
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripForm
public import SymPlGH.Even.Direct.Table.TableWordFoldReps
public import SymPlGH.Evaluation.Odd.Record.TransportUnbend

/-!
# The bent transport as a nested word subdivision

Lemmas 14.37, 13.25 and 14.36.

The bent transport through `Y` is the word subdivision over the letters of `Y` read from the right, the ports being the
running currents (`trNest`): at the letter `y` and the current `N` the gate `trGate y N` (the cup of `yᵛ` beside the
current, then the transport of `N` through `y`), around the identity of the current at the end. The far and dual
letters of a gate are read at its current (`PortNest`). Its output word is `Yᵛ N' Y` (`trNest_words`), and on index
lists the nested gates contract the letter transports over the running currents: it reads the transport through `Y` at
the reverse of the indices of `Yᵛ` (`mapRep_nestGate`, `mapRep_trNestW`). It is forced (`forced_trNestW`), so its
unbending, read at the ends of its parts, has the value of the transport on the input selected at `Y` and at the
current (`unitOf_unbendRead_nest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (Letter Word dualLetter transportLeafS castTarget OExpr Forced trW transportFoldS
  transportEntry MapRep cupRep capRep lsum idxList foldWord foldWordR foldDual foldDualR reverse_foldWordR
  length_foldWord unbendRead readsOn readsPos unbendCap)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The inner port of `W ++ [y]` is the next port of the inner port of `W`. -/
theorem innerPort_snoc {α π : Type} (nextPort : α → π → π) :
    ∀ (W : List α) (y : α) (N : π), innerPort nextPort (W ++ [y]) N = nextPort y (innerPort nextPort W N)
  | [], _, _ => rfl
  | a :: W, y, N => innerPort_snoc nextPort W y (nextPort a N)

/-- The running current at the end of the word read from the right is the current transported through the word. -/
theorem innerPort_reverse (tr : Letter → ℕ → ℕ) : ∀ (Y : Word) (N : ℕ), innerPort tr Y.reverse N = trW tr Y N
  | [], _ => rfl
  | y :: Y, N => by
      rw [List.reverse_cons, innerPort_snoc, innerPort_reverse tr Y N]
      rfl

section Nest

variable (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y])

/-- **The bent transport as a nested word subdivision** (Lemma 14.37): over the letters of `Y` read from the
right, the ports being the running currents, the far and dual letters of a gate read at its current, around the
identity of the current at the end. -/
def trNest (Y : Word) (N : ℕ) :
    Expr R.signature [cl N] (PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      Y.reverse N [cl (innerPort tr Y.reverse N)]) :=
  PortNest.nestStrip (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr (portW := fun M => [cl M])
    (trGate lo cl tr tp tin tout cupG) Y.reverse N (Expr.id [cl (innerPort tr Y.reverse N)])

/-- The output word of the nested subdivision is `Yᵛ N' Y`. -/
theorem trNest_words (Y : Word) (N : ℕ) :
    PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr Y.reverse N
        [cl (innerPort tr Y.reverse N)] =
      foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N) := by
  rw [PortNest.stripOut_eq, innerPort_reverse]
  have h2 : (PortNest.lettersAt tr (fun y M => lo M y) Y.reverse N).reverse = foldWord lo tr Y N := by
    rw [show PortNest.lettersAt tr (fun y M => lo M y) Y.reverse N = foldWordR lo tr Y.reverse N from rfl,
      reverse_foldWordR, List.reverse_reverse]
  rw [h2]
  rfl

/-- **The nested subdivision on the words of the bend.** -/
def trNestW (Y : Word) (N : ℕ) :
    Expr R.signature [cl N] (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) :=
  castTarget (trNest_words lo cl tr Y N) (trNest lo cl tr tp tin tout cupG Y N)

end Nest

section Values

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}

/-- An index of a word is an index of any equal word. -/
theorem exists_idxList_eq {n : ℕ} {dim : Fin n → ℕ} {w w' : List (Fin n)} (h : w = w') (y : WordIdx dim w) :
    ∃ y' : WordIdx dim w', idxList dim w' y' = idxList dim w y := by
  subst h
  exact ⟨y, rfl⟩

/-- **The gate of a letter reads the letter transport at the index of `yᵛ`** (Lemma 14.37): the cup of `yᵛ` passes the
index of the far letter to the travelling letter. -/
theorem mapRep_trGate (cups : ∀ N y, MapRep R.letterDim R.signatureMat (cupG N y) (cupRep 1))
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    {leafE : Letter → ℕ → List ℕ → List ℕ → L.K}
    (leaf : ∀ x M, MapRep R.letterDim R.signatureMat (transportLeafS lo cl tr tp tin tout x M) (leafE x M))
    (y : Letter) (N : ℕ) :
    MapRep R.letterDim R.signatureMat (trGate lo cl tr tp tin tout cupG y N)
      (fun o i => leafE y N (o.drop 1) (o.take 1 ++ i)) := by
  have h := SymPlGH.Record.Direct.mapRep_comp
    (SymPlGH.Record.Direct.mapRep_tensor (cups N y)
      (SymPlGH.Record.Direct.mapRep_id (S := R.signature) (dim := R.letterDim) (mat := R.signatureMat) [cl N]))
    (SymPlGH.Record.Direct.mapRep_tensor (f := Expr.id (S := R.signature) [lo (tr y N) (dualLetter y)])
      (g := transportLeafS lo cl tr tp tin tout y N)
      (SymPlGH.Record.Direct.mapRep_id (S := R.signature) (dim := R.letterDim) (mat := R.signatureMat)
        [lo (tr y N) (dualLetter y)]) (leaf y N))
  refine h.congr fun o i => ?_
  obtain ⟨z, m', x, ⟨⟩⟩ := o
  obtain ⟨k, ⟨⟩⟩ := i
  change SymPlGH.Record.Direct.lsum R.letterDim [lo (tr y N) (dualLetter y), lo N y, cl N] (fun m =>
      ((if [z.val] = m.take 1 then (1 : L.K) else 0) * leafE y N [m'.val, x.val] (m.drop 1)) *
        (cupRep 1 (m.take 2) [] * if m.drop 2 = [k.val] then 1 else 0)) =
    leafE y N [m'.val, x.val] [z.val, k.val]
  have hzy : z.val < R.letterDim (lo N y) := by rw [← hdual y N]; exact z.isLt
  simp only [SymPlGH.Record.Direct.lsum_cons]
  rw [Finset.sum_eq_single z (fun a _ ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
    have hza : ¬ (z.val = a.val) := fun e => ha (Fin.ext e.symm)
    simp [SymPlGH.Record.Direct.lsum, SymPlGH.Record.Direct.idxList, hza]) (by simp)]
  rw [Finset.sum_eq_single ⟨z.val, hzy⟩ (fun b _ hb => Finset.sum_eq_zero fun c _ => by
    have hb' : ¬ (b.val = z.val) := fun e => hb (Fin.ext e)
    simp [SymPlGH.Record.Direct.lsum, SymPlGH.Record.Direct.idxList, cupRep, hb']) (by simp)]
  rw [Finset.sum_eq_single k (fun c _ hc => by
    have hc' : ¬ (c.val = k.val) := fun e => hc (Fin.ext e)
    simp [SymPlGH.Record.Direct.lsum, SymPlGH.Record.Direct.idxList, hc']) (by simp)]
  simp [SymPlGH.Record.Direct.lsum, SymPlGH.Record.Direct.idxList, cupRep]

/-- An index of the output word of a nested subdivision around one current: the far indices, the index of the current,
the dual indices. -/
theorem idxList_trStrip (W : Word) (M : ℕ)
    (o : WordIdx R.letterDim (PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr W M
      [cl (innerPort tr W M)])) :
    ∃ (A : List ℕ) (n' : Fin (R.letterDim (cl (innerPort tr W M)))) (B : List ℕ),
      SymPlGH.Record.Direct.idxList R.letterDim _ o = A ++ (n'.val :: B) ∧ A.length = W.length ∧
        B.length = W.length := by
  obtain ⟨o', ho'⟩ := exists_idxList_eq (PortNest.stripOut_eq (fun y M => lo (tr y M) (dualLetter y))
    (fun y M => lo M y) tr W M [cl (innerPort tr W M)]) o
  rw [← ho', SymPlGH.Record.Direct.idxList_append]
  obtain ⟨n', b⟩ := (appendEquiv R.letterDim (PortNest.lettersAt tr (fun y M => lo (tr y M) (dualLetter y)) W M)
    ([cl (innerPort tr W M)] ++ (PortNest.lettersAt tr (fun y M => lo M y) W M).reverse) o').2
  refine ⟨SymPlGH.Record.Direct.idxList R.letterDim (PortNest.lettersAt tr (fun y M => lo (tr y M) (dualLetter y)) W M)
    (appendEquiv R.letterDim (PortNest.lettersAt tr (fun y M => lo (tr y M) (dualLetter y)) W M)
      ([cl (innerPort tr W M)] ++ (PortNest.lettersAt tr (fun y M => lo M y) W M).reverse) o').1,
    n', SymPlGH.Record.Direct.idxList R.letterDim _ b, rfl, ?_, ?_⟩
  · rw [SymPlGH.Record.Direct.length_idxList, PortNest.length_lettersAt]
  · rw [SymPlGH.Record.Direct.length_idxList]
    simp [PortNest.length_lettersAt]

/-- The sum over the indices of the empty word is the value at the empty index list. -/
alias lsum_nil' := SymPlGH.Record.Direct.lsum_nil

/-- **The nested gates contract the letter transports over the running currents** (Lemma 14.37): the nested
subdivision over `W` reads the transport through the reverse of `W` at the reverse of the indices of its far word. -/
theorem mapRep_nestGate (cups : ∀ N y, MapRep R.letterDim R.signatureMat (cupG N y) (cupRep 1))
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    {leafE : Letter → ℕ → List ℕ → List ℕ → L.K}
    (leaf : ∀ x M, MapRep R.letterDim R.signatureMat (transportLeafS lo cl tr tp tin tout x M) (leafE x M)) :
    ∀ (W : Word) (N : ℕ), MapRep R.letterDim R.signatureMat
      (PortNest.nestStrip (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr (portW := fun M => [cl M])
        (trGate lo cl tr tp tin tout cupG) W N (Expr.id [cl (innerPort tr W N)]))
      (fun o i => transportEntry cl tr R.letterDim leafE W.reverse N (o.drop W.length) ((o.take W.length).reverse ++ i))
  | [], N => (SymPlGH.Record.Direct.mapRep_id (S := R.signature) (dim := R.letterDim) (mat := R.signatureMat)
      [cl N]).congr fun o i => by simp [transportEntry]
  | y :: W₀, N => by
      have IH := mapRep_nestGate cups hdual leaf W₀ (tr y N)
      refine (SymPlGH.Record.Direct.mapRep_comp (mapRep_trGate cups hdual leaf y N)
        (SymPlGH.Record.Direct.mapRep_tensor
          (SymPlGH.Record.Direct.mapRep_id (S := R.signature) (dim := R.letterDim) (mat := R.signatureMat)
            [lo (tr y N) (dualLetter y)])
          (SymPlGH.Record.Direct.mapRep_tensor IH
            (SymPlGH.Record.Direct.mapRep_id (S := R.signature) (dim := R.letterDim) (mat := R.signatureMat)
              [lo N y])))).congr fun o i => ?_
      obtain ⟨z, o'⟩ := o
      obtain ⟨k, ⟨⟩⟩ := i
      -- the output indices: the far letter, the subdivision of `W₀`, the dual letter
      have hsplit := SymPlGH.Record.Direct.idxList_append R.letterDim
        (PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr W₀ (tr y N)
          [cl (innerPort tr W₀ (tr y N))]) [lo N y] o'
      obtain ⟨A, n', B, hAB, hA, hB⟩ := idxList_trStrip (lo := lo) (cl := cl) (tr := tr) W₀ (tr y N)
        (appendEquiv R.letterDim
          (PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr W₀ (tr y N)
            [cl (innerPort tr W₀ (tr y N))]) [lo N y] o').1
      obtain ⟨x, hx⟩ : ∃ x : Fin (R.letterDim (lo N y)), SymPlGH.Record.Direct.idxList R.letterDim [lo N y]
          (appendEquiv R.letterDim
            (PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr W₀ (tr y N)
              [cl (innerPort tr W₀ (tr y N))]) [lo N y] o').2 = [x.val] :=
        ⟨(appendEquiv R.letterDim
          (PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr W₀ (tr y N)
            [cl (innerPort tr W₀ (tr y N))]) [lo N y] o').2.1, rfl⟩
      generalize hO : SymPlGH.Record.Direct.idxList R.letterDim ([lo (tr y N) (dualLetter y)] ++
        (PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr W₀ (tr y N)
          [cl (innerPort tr W₀ (tr y N))] ++ [lo N y])) (z, o') = O
      have hO' : O = z.val :: (A ++ (n'.val :: (B ++ [x.val]))) := by
        rw [← hO]
        change z.val :: SymPlGH.Record.Direct.idxList R.letterDim
          (PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr W₀ (tr y N)
            [cl (innerPort tr W₀ (tr y N))] ++ [lo N y]) o' = _
        rw [hsplit, hAB, hx]
        simp
      subst hO'
      have hS₀ : (PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr W₀ (tr y N)
          [cl (innerPort tr W₀ (tr y N))]).length = A.length + (1 + A.length) := by
        rw [PortNest.length_stripOut, hA]; rfl
      have hk : SymPlGH.Record.Direct.idxList R.letterDim [cl N] (k, PUnit.unit) = [k.val] := rfl
      have e1 : List.take (A.length + (1 + A.length)) (A ++ n'.val :: (B ++ [x.val])) = A ++ n'.val :: B := by
        rw [show A ++ n'.val :: (B ++ [x.val]) = (A ++ n'.val :: B) ++ [x.val] by simp]
        exact List.take_left' (by simp [hA, hB]; omega)
      have e2 : List.drop (A.length + (1 + A.length)) (A ++ n'.val :: (B ++ [x.val])) = [x.val] := by
        rw [show A ++ n'.val :: (B ++ [x.val]) = (A ++ n'.val :: B) ++ [x.val] by simp]
        exact List.drop_left' (by simp [hA, hB]; omega)
      simp only [hk, hS₀, ← hA, List.length_cons, List.length_nil, List.reverse_cons, Nat.zero_add,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, e1, e2, List.take_left,
        List.drop_left, List.singleton_append]
      -- the transport through `W₀ᵛ y`, split at its last letter
      have hn' : n'.val < R.letterDim (cl (trW tr W₀.reverse (trW tr [y] N))) := by
        have e : trW tr W₀.reverse (trW tr [y] N) = innerPort tr W₀ (tr y N) := by
          show trW tr W₀.reverse (tr y N) = _
          rw [← innerPort_reverse tr W₀.reverse (tr y N), List.reverse_reverse]
        rw [e]
        exact n'.isLt
      rw [show (A.reverse ++ [z.val]) ++ [k.val] = A.reverse ++ [z.val, k.val] by simp,
        SymPlGH.Record.Direct.transportEntry_append (cl := cl) (tr := tr) leafE [y] N [x.val] [z.val, k.val]
          W₀.reverse n'.val B A.reverse hn' (by simp [hB]) (by simp [hA])]
      -- the sum over the middle word: the far letter and the dual letter are fixed
      simp only [SymPlGH.Record.Direct.lsum_cons, lsum_nil', List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.singleton_append]
      rw [Finset.sum_eq_single z (fun a _ ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
          have hza : ¬ (z.val = a.val) := fun e => ha (Fin.ext e.symm)
          simp [hza]) (by simp)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single x (fun c _ hc => by
          have hxc : ¬ (x.val = c.val) := fun e => hc (Fin.ext e.symm)
          simp [hxc]) (by simp),
        SymPlGH.Record.Direct.transportEntry_single (cl := cl) (tr := tr) leafE y N b.val x.val z.val k.val k.isLt]
      simp only [↓reduceIte, one_mul, mul_one]
      rfl

/-- **The nested subdivision on the words of the bend reads the transport at the reverse of the indices of `Yᵛ`**
(Lemma 14.37). -/
theorem mapRep_trNestW (cups : ∀ N y, MapRep R.letterDim R.signatureMat (cupG N y) (cupRep 1))
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    {leafE : Letter → ℕ → List ℕ → List ℕ → L.K}
    (leaf : ∀ x M, MapRep R.letterDim R.signatureMat (transportLeafS lo cl tr tp tin tout x M) (leafE x M))
    (Y : Word) (N : ℕ) :
    MapRep R.letterDim R.signatureMat (trNestW lo cl tr tp tin tout cupG Y N)
      (fun o i => transportEntry cl tr R.letterDim leafE Y N (o.drop Y.length) ((o.take Y.length).reverse ++ i)) := by
  have hN := mapRep_nestGate (tin := tin) (tout := tout) (cupG := cupG) cups hdual leaf Y.reverse N
  rw [List.reverse_reverse, List.length_reverse] at hN
  exact (SymPlGH.Record.Direct.mapRep_castTarget _ _ _).mpr hN

end Values

section Forced

variable {laws : R.Laws}

/-- **A nested subdivision of forced gates around a forced child is forced**, the gates forced at the letters of the
word, which satisfy `Q`. -/
theorem forced_portNest {α π : Type} {far dualL : α → π → Fin R.letters} {nextPort : α → π → π}
    {portW : π → List (Fin R.letters)}
    {gate : ∀ (a : α) (P : π), Expr R.signature (portW P) ([far a P] ++ (portW (nextPort a P) ++ [dualL a P]))}
    {Q : α → Prop} (hg : ∀ a, Q a → ∀ P, Forced R laws (gate a P)) :
    ∀ (W : List α), (∀ a ∈ W, Q a) → ∀ (P : π) {Y : List (Fin R.letters)}
      (C : Expr R.signature (portW (innerPort nextPort W P)) Y),
      Forced R laws C → Forced R laws (PortNest.nestStrip far dualL nextPort gate W P C)
  | [], _, _, _, _, hC => hC
  | a :: W, hW, P, _, C, hC => ⟨hg a (hW a List.mem_cons_self) P,
      ⟨trivial, ⟨forced_portNest hg W (fun b hb => hW b (List.mem_cons_of_mem _ hb)) (nextPort a P) C hC,
        trivial⟩⟩⟩

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}

/-- **The nested subdivision of the bent transport is forced** when the cups of the letters and the letter transports
at the letters of the word, which satisfy `Q`, are. -/
theorem forced_trNestW (hFcup : ∀ N y, Forced R laws (cupG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ N, R.NaturalCoupon laws (tp x N)) (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y) :
    Forced R laws (trNestW lo cl tr tp tin tout cupG Y N) :=
  (SymPlGH.Record.Direct.forced_castTarget _ _).mpr
    (forced_portNest (gate := trGate lo cl tr tp tin tout cupG) (Q := Q)
      (fun y hy M => forced_trGate hFcup (natural y hy M)) Y.reverse (fun y hy => hY y (List.mem_reverse.mp hy))
      N (Expr.id [cl (innerPort tr Y.reverse N)]) trivial)

/-- **The unbending of the nested subdivision, read at the ends of its parts, has the value of the transport**
(Lemma 14.37) on the input selected at `Y` and at the current, read at its output, when the readers of `Yᵛ`
are the mirror of the selection of `Y`; the letters of `Y` satisfy `Q`, at which the letter transports are natural. -/
theorem unitOf_unbendRead_nest
    {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}
    (hFcup : ∀ N y, Forced R laws (cupG N y)) (hFcap : ∀ N y, Forced R laws (capG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (cups : ∀ N y, MapRep R.letterDim R.signatureMat (cupG N y) (cupRep 1))
    (caps : ∀ N y, MapRep R.letterDim R.signatureMat (capG N y) (capRep 1))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y)
    (ℓU : Expr.Labels R.Perms R.readerCount (unbendRead lo tr capG cl Y N (trNestW lo cl tr tp tin tout cupG Y N)))
    (hcU : R.ConsistentNode laws (unbendRead lo tr capG cl Y N (trNestW lo cl tr tp tin tout cupG Y N)) ℓU)
    (ℓF : Expr.Labels R.Perms R.readerCount (transportFoldS lo cl tr tp tin tout Y N))
    (hcF : R.ConsistentNode laws (transportFoldS lo cl tr tp tin tout Y N) ℓF)
    (p q pX pi : ℕ → ℕ) (hdiag : TurnDiag Y.length (R.appendPos (foldWord lo tr Y N) p q))
    (hq : ∀ k : Fin (foldDual lo tr Y N).length, q k < R.readerCount ((foldDual lo tr Y N).get k))
    (hout : R.Agree (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) (readsPos _ ℓU.2.1.2.2.2.2)
      (R.appendPos (foldDual lo tr Y N) q pX))
    (hcap : ∀ ℓ2 : Expr.Labels R.Perms R.readerCount (Expr.tensor
        (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
        (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))), HEq ℓU.2.2 ℓ2 →
      R.Agree (foldWord lo tr Y N ++ foldDual lo tr Y N) (readsPos _ ℓ2.2.1.2.1)
        (R.appendPos (foldWord lo tr Y N) p q)) :
    R.unitOf laws (unbendRead lo tr capG cl Y N (trNestW lo cl tr tp tin tout cupG Y N)) ℓU *
        R.selAt laws (foldWord lo tr Y N ++ [cl N]) (R.appendPos (foldWord lo tr Y N) p pi) =
      R.selAt laws (cl (trW tr Y N) :: foldWord lo tr Y N) pX *
        (R.unitOf laws (transportFoldS lo cl tr tp tin tout Y N) ℓF *
          R.selAt laws (foldWord lo tr Y N ++ [cl N]) (R.appendPos (foldWord lo tr Y N) p pi)) := by
  have leaf : ∀ x M, MapRep R.letterDim R.signatureMat (transportLeafS lo cl tr tp tin tout x M)
      ((exists_mapRep (dim := R.letterDim) (mat := R.signatureMat) (transportLeafS lo cl tr tp tin tout x M)).choose) :=
    fun x M => (exists_mapRep (dim := R.letterDim) (mat := R.signatureMat)
      (transportLeafS lo cl tr tp tin tout x M)).choose_spec
  exact unitOf_unbendRead_fold hFcap natural caps hcapT hdual Y N hY _ (forced_trNestW hFcup natural Y N hY)
    (SymPlGH.Record.Direct.mapRep_transportFoldS (dim := R.letterDim) (mat := R.signatureMat) _ leaf Y N)
    (mapRep_trNestW cups hdual leaf Y N) ℓU hcU ℓF hcF p q pX pi hdiag hq hout hcap

end Forced

end SymPlGH.Evaluation.Odd.Record
