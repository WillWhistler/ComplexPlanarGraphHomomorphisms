module

public import SymPlGH.Evaluation.Odd.Record.TransportUnbendStep
public import SymPlGH.Evaluation.Odd.Record.RowsSelectedOut
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.TermNodeResolve

/-!
# The rows of a transport of a current with two bounded ends

Lemma 14.37 (a transport with its current arguments read at two bounded ends, Lemma 14.24, is of this form, the
incoming `N` leg restricted at its own position, a bounded operation), Lemma 14.24, Lemmas 13.25 and 14.36.

The letters passed by the current are read relative to the current on their right. At a selected input `Y p, N i` and
a selected output `N' j, Y p'`, the rows of the transport of the current `N` through `Y` are those of the unbending of
the nested subdivision, read with the readers of `Yᵛ` at the mirror of the selection of `Y` and the readers of `N' Y` at
the selected output (`WordLines.fullRowOf_unbendRead_nest`): the values agree between the two selections
(`unitOf_unbendRead_nest`), and rows depend on nothing else (`WordLines.fullRowOf_congr_selOut`). The slot `j` of the
output current is free: no equal-position assertion between `i` and `j` is made.

The handle `trUE` (the unbending of the bent transport, the letter updates read off at the current) represents these
rows (`trUE_rep`) under the specifications of the identity handles, of the read cap of `Y` against `Yᵛ`
(`UnbendCapRep`, obtained from a handle of the read caps of words by `unbendCapRep_of_readCapRep`), of the probe and
read-off tables and of the bank of the levels. The transport read at its new current has the rows of the transport at
every output whose first letter is at the slot of its bounded read (`WordLines.fullRowOf_transportReadS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open RecordDatum
open SymPlGH.Record.Direct (Letter Word dualLetter OExpr Forced MapRep cupRep capRep trW transportFoldS transportReadS
  boundedRead readsOn readsPos unbendCap unbendRead foldWord foldDual length_foldWord length_foldDual)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}

section Rows

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}

/-- **The positions of a selected word are those of its first `n` letters followed by the rest.** -/
theorem appendPos_posOf_self (u : List (Fin R.letters)) (p : ℕ → ℕ) :
    R.appendPos u p (fun k => p (k + u.length)) = p := by
  funext k
  unfold RecordDatum.appendPos
  split_ifs with hk
  · rfl
  · show p (k - u.length + u.length) = p k
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt hk)]

/-- **The rows of the transport of a current with two bounded ends are those of the unbending of the nested
subdivision** (Lemmas 14.37 and 14.24): at a selected input and a selected output, when the readers of `Yᵛ`
are the mirror of the moved selection of `Y` and the readers of `N' Y` read the selected output; the letters of `Y`
satisfy `Q`, at which the letter transports are natural. -/
theorem WordLines.fullRowOf_unbendRead_nest (W : WordLines M) (hsize : ∀ b, 0 < M.size b)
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
    (h : R.Perms) (su sv : SelWord R) (eu : su.letters = foldWord lo tr Y N ++ [cl N])
    (ev : sv.letters = cl (trW tr Y N) :: foldWord lo tr Y N)
    (q : ℕ → ℕ) (hdiag : TurnDiag Y.length (R.appendPos (foldWord lo tr Y N) (R.posOf (SelWord.move h su)) q))
    (hq : ∀ k : Fin (foldDual lo tr Y N).length, q k < R.readerCount ((foldDual lo tr Y N).get k))
    (hout : R.Agree (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) (readsPos _ ℓU.2.1.2.2.2.2)
      (R.appendPos (foldDual lo tr Y N) q (R.posOf sv)))
    (hcap : ∀ ℓ2 : Expr.Labels R.Perms R.readerCount (Expr.tensor
        (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
        (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))), HEq ℓU.2.2 ℓ2 →
      R.Agree (foldWord lo tr Y N ++ foldDual lo tr Y N) (readsPos _ ℓ2.2.1.2.1)
        (R.appendPos (foldWord lo tr Y N) (R.posOf (SelWord.move h su)) q))
    (c : Fin M.blocks) :
    W.fullRowOf hsize (unbendRead lo tr capG cl Y N (trNestW lo cl tr tp tin tout cupG Y N)) ℓU h su sv eu ev c =
      W.fullRowOf hsize (transportFoldS lo cl tr tp tin tout Y N) ℓF h su sv eu ev c := by
  classical
  refine W.fullRowOf_congr_selOut hsize h su sv eu ev ?_ c
  have key := unitOf_unbendRead_nest hFcup hFcap natural cups caps hcapT hdual Y N hY ℓU hcU ℓF hcF
    (R.posOf (SelWord.move h su)) q (R.posOf sv)
    (fun k => R.posOf (SelWord.move h su) (k + (foldWord lo tr Y N).length)) hdiag hq hout hcap
  rw [appendPos_posOf_self] at key
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, R.selAt_mul laws, Matrix.mul_assoc]
  have hA : R.Agree (cl (trW tr Y N) :: foldWord lo tr Y N) (R.posOf sv) (R.posOf sv) := fun _ _ => rfl
  simp only [hA, ↓reduceIte]

end Rows

/-! ## The read cap of `Y` against `Yᵛ` -/

section Cap

variable {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

end Cap

section CapRows

variable {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (A : SelAlg R) (T : EvenTables M hsize Λ val) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **An entry function represents the rows of a cap read at its input** (Lemmas 14.23 and 14.37) at every selected word
`κ` of its readers, consistent labelling, twist, input selected word and column. -/
def CapRowsRep {u : List (Fin R.letters)} (C : OExpr R.signature u [])
    (F : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry) (W : WordLines M) : Prop :=
  ∀ (κ : A.Sel) (ℓC : Expr.Labels R.Perms R.readerCount (Expr.comp (readsOn (S := R.signature) u) C)),
    R.ConsistentNode laws (Expr.comp (readsOn (S := R.signature) u) C) ℓC → ∀ (h h' : R.Perms), h' = h →
    ∀ (σ' : A.Sel) (su' : SelWord R), A.den σ' = su' → ∀ (eu' : su'.letters = u),
    A.den κ = outSel couponOut (readsOn (S := R.signature) u) ℓC.2.1 su' →
    ∀ (sv' : SelWord R) (ev' : sv'.letters = []) (c : Fin M.blocks),
    sv' = outSel couponOut (Expr.comp (readsOn (S := R.signature) u) C) ℓC (SelWord.move h' su') →
    T.Represents (F h σ' κ c) (W.fullRowOf hsize (Expr.comp (readsOn (S := R.signature) u) C) ℓC h' su' sv' eu' ev' c)

variable (lo : ℕ → Letter → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] [])

/-- **An entry function represents the read cap of `Y` against its dual word** (Section 14). -/
abbrev UnbendCapRep (F : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry) (W : WordLines M) (Y : Word) (N : ℕ) :
    Prop :=
  CapRowsRep A T couponOut (unbendCap lo tr capG Y N) F W

variable {A T couponOut}

/-- **The rows of a cap read at its input pass along an equality of the cap with its word.** -/
theorem CapRowsRep.transfer {u u' : List (Fin R.letters)} (hu : u = u') {C : OExpr R.signature u []}
    {C' : OExpr R.signature u' []} (hC : HEq C C') {F : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry}
    {W : WordLines M} (h : CapRowsRep A T couponOut C F W) : CapRowsRep A T couponOut C' F W := by
  subst hu
  cases hC
  exact h

/-- **A handle of the read caps of words represents the rows of the genuine cap of a word read at its input.** -/
theorem capRowsRep_of_readCapRep {loProgram : Letter → Fin R.letters}
    {letterCap : ∀ a : Letter, OExpr R.signature [loProgram (dualLetter a), loProgram a] []} (w : Word)
    (hl : LineExpr M (SymPlGH.Record.Direct.readCap loProgram letterCap w))
    {F : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry} {W : WordLines M}
    (hrc : ReadCapRep (laws := laws) (hsize := hsize) loProgram letterCap A T couponOut F W w) :
    CapRowsRep A T couponOut (SymPlGH.Record.Direct.wordCap loProgram letterCap w) F W := by
  intro κ ℓC hcC h h' hh σ' su' hσ' eu' hκ' sv' ev' c hsv'
  exact hrc hl ℓC h h' hcC hh σ' su' hσ' eu' κ hκ' sv' ev' c hsv'

end CapRows

/-! ## The handle of a transport with two bounded ends -/

section Handle

variable (tr : Letter → ℕ → ℕ) {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (P : ProbeTables M hsize Λ val) (T : EvenTables M hsize Λ val) (Rd : ReadTables P T) (A : SelAlg R)
  (gateE : Letter → ℕ → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)

/-- **The entry of the transport of a current through `Y` with two bounded ends** (Lemmas 14.37 and 14.24): the
unbending of the bent transport, read with the readers of `Yᵛ` at the selected word `ν` and the readers of `N' Y` at the
selected output `τ`. -/
def trUE (Y : Word) (N : ℕ) (idY idN idX : R.Perms → A.Sel → Fin M.blocks → T.Entry)
    (capE : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry) (ν : A.Sel) (h : R.Perms) (σ τ : A.Sel)
    (col : Fin M.blocks) : T.Entry :=
  unbendE A T Y.length idY (fun h' σ' c' => bentE tr P T Rd A gateE idE Y N idN (A.cat ν τ) h' σ' c') capE idX
    (A.cat (A.take Y.length (A.move h σ)) (A.cat ν τ)) (A.cat (A.take Y.length (A.move h σ)) ν) h σ col

end Handle

section HandleSpec

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {P : ProbeTables M hsize Λ val} {T : EvenTables M hsize Λ val} {Rd : ReadTables P T} {A : SelAlg R}
  {gateE : Letter → ℕ → R.Perms → P.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- The positions of the first letters of a selected word. -/
theorem posOf_take_lt (sw : SelWord R) (n k : ℕ) (hk : k < n) : R.posOf (sw.take n) k = R.posOf sw k := by
  unfold RecordDatum.posOf
  rw [List.getElem?_take_of_lt hk]

/-- The positions of a selected word are below the reader counts of its letters. -/
theorem posOf_lt_readerCount (sw : SelWord R) {u : List (Fin R.letters)} (hu : sw.letters = u) (k : Fin u.length) :
    R.posOf sw k < R.readerCount (u.get k) := by
  subst hu
  have hk : k.val < sw.length := by simpa [SelWord.letters] using k.isLt
  unfold RecordDatum.posOf
  rw [List.getElem?_eq_getElem hk]
  simp only [Option.map_some, Option.getD_some, List.get_eq_getElem, SelWord.letters, List.getElem_map]
  exact sw[k.val].2.isLt

/-- **The handle of a transport with two bounded ends represents its full rows** (Lemmas 14.37 and 14.24):
at every consistent labelling of the transport fold, twist, selected input `Y p, N i` and selected output `N' j, Y p'`
(the slot `j` free), when the selected word `ν` on `Yᵛ` is diagonal to the moved selection of `Y`, under the
specifications of the identity handles, of the read cap of `Y` against `Yᵛ`, of the gate entries at the letters of `Q`
and the identity entries of the probe tables and of the read-off tables, the banks, and the laws of the genuine cups and
caps of the letters at their currents, when the transport fold, the cups of the gates along the word and the cap of `Y`
against `Yᵛ` are line expressions; the letters of `Y` satisfy `Q`, at which the letter transports are natural. -/
theorem trUE_rep_on (W : WordLines M) (ML : MultLines M hsize)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hFcup : ∀ N y, Forced R laws (cupG N y)) (hFcap : ∀ N y, Forced R laws (capG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (cups : ∀ N y, MapRep R.letterDim R.signatureMat (cupG N y) (cupRep 1))
    (caps : ∀ N y, MapRep R.letterDim R.signatureMat (capG N y) (capRep 1))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    (hgateE : ∀ (y : Letter), Q y → ∀ (M' : ℕ) (h : R.Perms)
      (ℓg : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y M')),
      R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y M') ℓg →
      P.LRepresents (gateE y M' h) ([lo (tr y M') (dualLetter y)] ++ ([cl (tr y M')] ++ [lo M' y]))
        (ML.lmat (trGate lo cl tr tp tin tout cupG y M') ℓg h))
    (hidE : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      P.Represents (idE s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    (hreadT : ∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c' : Fin M.blocks) (r : Fin P.n),
      InLines T.rep (M.readRow hsize [x] rfl c' (P.rep r)))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y) (hlF : LineExpr M (transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2)) (hcapY : LineExpr M (unbendCap lo tr capG Y N))
    (hSB : PortNest.StripBank (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      (portW := fun M => [cl M]) (trGate lo cl tr tp tin tout cupG) ML P Y.reverse N
      (Expr.id [cl (innerPort tr Y.reverse N)]) 1)
    {idY idN idX : R.Perms → A.Sel → Fin M.blocks → T.Entry}
    {capE : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry}
    (hidY : IdRep A T idY W (foldWord lo tr Y N)) (hidN : IdRep A T idN W [cl N])
    (hidX : IdRep A T idX W (cl (trW tr Y N) :: foldWord lo tr Y N))
    (hrc : UnbendCapRep A T couponOut lo tr capG capE W Y N)
    (ℓF : Expr.Labels R.Perms R.readerCount (transportFoldS lo cl tr tp tin tout Y N))
    (hcF : R.ConsistentNode laws (transportFoldS lo cl tr tp tin tout Y N) ℓF)
    (h : R.Perms) (σ : A.Sel) (su : SelWord R) (hσ : A.den σ = su) (eu : su.letters = foldWord lo tr Y N ++ [cl N])
    (τ : A.Sel) (sv : SelWord R) (hτ : A.den τ = sv) (ev : sv.letters = cl (trW tr Y N) :: foldWord lo tr Y N)
    (ν : A.Sel) (hνl : (A.den ν).letters = foldDual lo tr Y N)
    (hdiag : TurnDiag Y.length (R.appendPos (foldWord lo tr Y N) (R.posOf (SelWord.move h su)) (R.posOf (A.den ν))))
    (col : Fin M.blocks) :
    T.Represents (trUE tr P T Rd A gateE idE Y N idY idN idX capE ν h σ τ col)
      (W.fullRowOf hsize (transportFoldS lo cl tr tp tin tout Y N) ℓF h su sv eu ev col) := by
  classical
  have lenY : (foldWord lo tr Y N).length = Y.length := length_foldWord lo tr Y N
  have lenD : (foldDual lo tr Y N).length = Y.length := length_foldDual lo tr Y N
  have lenν : (A.den ν).length = Y.length := by
    have := congrArg List.length hνl
    simpa [SelWord.letters, lenD] using this
  have hmove : (SelWord.move h su).letters = foldWord lo tr Y N ++ [cl N] := by rw [SelWord.letters_move, eu]
  have hsulen : su.length = Y.length + 1 := by
    have := congrArg List.length eu
    simpa [SelWord.letters, lenY] using this
  have lenTakeA : (A.den (A.take Y.length (A.move h σ))).length = Y.length := by
    rw [A.den_take, List.length_take, A.den_move, hσ, length_move_sel, hsulen]
    omega
  -- the labels of the unbending: the bent transport read at `ν τ`
  obtain ⟨ℓT, hcT⟩ := exists_consistent_forced (laws := laws) _ (forced_trNestW hFcup natural Y N hY)
  have hνt : SelWord.letters (A.den (A.cat ν τ)) =
      foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N) := by
    rw [A.den_cat, SelWord.letters_append, hνl, hτ, ev]
  let ℓR := RecordDatum.readsLabelsOf _ (A.den (A.cat ν τ)) hνt
  have hcR := RecordDatum.consistent_readsLabelsOf laws _ _ hνt
  let ℓB : Expr.Labels R.Perms R.readerCount (trBent lo cl tr tp tin tout cupG Y N) :=
    (R.topLabel (readsOn (S := R.signature) _) ℓR * R.topLabel (trNestW lo cl tr tp tin tout cupG Y N) ℓT, ℓT, ℓR)
  have hcB : R.ConsistentNode laws (trBent lo cl tr tp tin tout cupG Y N) ℓB := ⟨hcT, hcR, rfl⟩
  have htB : R.topLabel (trBent lo cl tr tp tin tout cupG Y N) ℓB = 1 := by
    change R.topLabel (readsOn (S := R.signature) _) ℓR * R.topLabel (trNestW lo cl tr tp tin tout cupG Y N) ℓT = 1
    rw [SymPlGH.Record.Direct.readsOn_topLabel _ _ hcR, topLabel_forced _ _ (forced_trNestW hFcup natural Y N hY) hcT,
      mul_one]
  -- the read cap at the moved selection of `Y` and `ν`
  obtain ⟨ℓcap, hccap⟩ := exists_consistent_forced (laws := laws) _ (forced_unbendCap (laws := laws) hFcap Y N)
  have hκt : SelWord.letters (A.den (A.cat (A.take Y.length (A.move h σ)) ν)) =
      foldWord lo tr Y N ++ foldDual lo tr Y N := by
    rw [A.den_cat, SelWord.letters_append, A.den_take, A.den_move, hσ, SelWord.letters_take, hmove, hνl,
      ← lenY, List.take_left' rfl]
  let ℓRr := RecordDatum.readsLabelsOf _ (A.den (A.cat (A.take Y.length (A.move h σ)) ν)) hκt
  have hcRr := RecordDatum.consistent_readsLabelsOf laws _ _ hκt
  let ℓG0 : Expr.Labels R.Perms R.readerCount (Expr.tensor
      (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
      (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))) :=
    (R.topLabel (unbendCap lo tr capG Y N) ℓcap * R.topLabel (readsOn (S := R.signature) _) ℓRr *
      R.topLabel (Expr.id (S := R.signature) (cl (trW tr Y N) :: foldWord lo tr Y N)) 1,
      (R.topLabel (unbendCap lo tr capG Y N) ℓcap * R.topLabel (readsOn (S := R.signature) _) ℓRr, ℓRr, ℓcap), 1)
  have hcG0 : R.ConsistentNode laws (Expr.tensor
      (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
      (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))) ℓG0 := ⟨⟨hcRr, hccap, rfl⟩, rfl, rfl⟩
  obtain ⟨ℓg, hgG, hcg⟩ := castSource_labels_rev (laws := laws)
    (List.append_assoc (foldWord lo tr Y N) (foldDual lo tr Y N) (cl (trW tr Y N) :: foldWord lo tr Y N)) _ ℓG0
  obtain ⟨ℓ0, h0, hout0, -, -⟩ := castSource_labels (laws := laws) (couponOut := couponOut)
    (List.append_assoc (foldWord lo tr Y N) (foldDual lo tr Y N) (cl (trW tr Y N) :: foldWord lo tr Y N)) _ ℓg
  have h0G : ℓ0 = ℓG0 := eq_of_heq (h0.symm.trans hgG)
  subst h0G
  -- the labels of the unbending
  let ℓU : Expr.Labels R.Perms R.readerCount
      (unbendRead lo tr capG cl Y N (trNestW lo cl tr tp tin tout cupG Y N)) :=
    (R.topLabel (SymPlGH.Record.Direct.castSource (List.append_assoc (foldWord lo tr Y N) (foldDual lo tr Y N)
        (cl (trW tr Y N) :: foldWord lo tr Y N)) (Expr.tensor
          (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
          (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N)))) ℓg *
      (R.topLabel (Expr.id (S := R.signature) (foldWord lo tr Y N)) 1 *
        R.topLabel (trBent lo cl tr tp tin tout cupG Y N) ℓB),
      (R.topLabel (Expr.id (S := R.signature) (foldWord lo tr Y N)) 1 *
        R.topLabel (trBent lo cl tr tp tin tout cupG Y N) ℓB, 1, ℓB), ℓg)
  have hcU : R.ConsistentNode laws (unbendRead lo tr capG cl Y N (trNestW lo cl tr tp tin tout cupG Y N)) ℓU :=
    ⟨⟨rfl, hcB, rfl⟩, hcg.mpr hcG0, rfl⟩
  -- the readers of the bent transport read `ν τ`, those of the cap the moved selection of `Y` and `ν`
  have hRpos : readsPos _ ℓR = R.posOf (A.den (A.cat ν τ)) := by
    rw [RecordDatum.readsPos_eq_posOf couponOut _ ℓR (A.den (A.cat ν τ)) hνt,
      RecordDatum.outSel_readsLabelsOf couponOut _ _ hνt _ hνt]
  have hRrpos : readsPos _ ℓRr = R.posOf (A.den (A.cat (A.take Y.length (A.move h σ)) ν)) := by
    rw [RecordDatum.readsPos_eq_posOf couponOut _ ℓRr _ hκt, RecordDatum.outSel_readsLabelsOf couponOut _ _ hκt _ hκt]
  have hq : ∀ k : Fin (foldDual lo tr Y N).length,
      R.posOf (A.den ν) k < R.readerCount ((foldDual lo tr Y N).get k) :=
    posOf_lt_readerCount (A.den ν) hνl
  have hout : R.Agree (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) (readsPos _ ℓU.2.1.2.2.2.2)
      (R.appendPos (foldDual lo tr Y N) (R.posOf (A.den ν)) (R.posOf sv)) := by
    intro k _
    change readsPos _ ℓR k = _
    rw [hRpos, A.den_cat, posOf_append, hνl, hτ]
  have hcap' : ∀ ℓ2 : Expr.Labels R.Perms R.readerCount (Expr.tensor
      (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
      (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))), HEq ℓU.2.2 ℓ2 →
      R.Agree (foldWord lo tr Y N ++ foldDual lo tr Y N) (readsPos _ ℓ2.2.1.2.1)
        (R.appendPos (foldWord lo tr Y N) (R.posOf (SelWord.move h su)) (R.posOf (A.den ν))) := by
    intro ℓ2 h2
    have h2G : ℓ2 = ℓG0 := eq_of_heq (h2.symm.trans hgG)
    subst h2G
    intro k _
    change readsPos _ ℓRr k = _
    rw [hRrpos, A.den_cat, posOf_append, A.den_take, A.den_move, hσ]
    unfold RecordDatum.appendPos
    have hlt : SelWord.letters ((SelWord.move h su).take Y.length) = foldWord lo tr Y N := by
      rw [SelWord.letters_take, hmove, ← lenY, List.take_left' rfl]
    rw [hlt]
    split_ifs with hk
    · rw [lenY] at hk
      exact posOf_take_lt _ _ _ hk
    · rfl
  rw [← W.fullRowOf_unbendRead_nest hsize hFcup hFcap natural cups caps hcapT hdual Y N hY ℓU hcU ℓF hcF h su sv eu ev
    (R.posOf (A.den ν)) hdiag hq hout hcap' col]
  -- the intermediate selected word and the output
  have hfo : outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp (trNestW lo cl tr tp tin tout cupG Y N) (readsOn (S := R.signature) _))) ℓU.2.1 (SelWord.move h su) =
      (SelWord.move h su).take Y.length ++ A.den (A.cat ν τ) := by
    change outSel couponOut (Expr.id (foldWord lo tr Y N)) 1
        (SelWord.move (R.topLabel (trBent lo cl tr tp tin tout cupG Y N) ℓB)
          ((SelWord.move h su).take (foldWord lo tr Y N).length)) ++
      outSel couponOut (readsOn (S := R.signature) _) ℓR (outSel couponOut (trNestW lo cl tr tp tin tout cupG Y N) ℓT
        ((SelWord.move h su).drop (foldWord lo tr Y N).length)) = _
    rw [htB, SelWord.move_one, lenY]
    congr 1
    refine RecordDatum.outSel_readsLabelsOf couponOut _ _ hνt _ ?_
    refine letters_outSel couponLetters _ ℓT _ ?_
    rw [SelWord.letters_drop, hmove, ← lenY, List.drop_left' rfl]
  have hμ : A.den (A.cat (A.take Y.length (A.move h σ)) (A.cat ν τ)) =
      outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp (trNestW lo cl tr tp tin tout cupG Y N) (readsOn (S := R.signature) _))) ℓU.2.1
        (SelWord.move h su) := by
    rw [hfo, A.den_cat, A.den_take, A.den_move, hσ]
  have hsvU : sv = outSel couponOut (unbendRead lo tr capG cl Y N (trNestW lo cl tr tp tin tout cupG Y N)) ℓU
      (SelWord.move h su) := by
    change sv = outSel couponOut _ ℓg (outSel couponOut _ ℓU.2.1 (SelWord.move h su))
    rw [hout0, ← hμ]
    change sv = outSel couponOut (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
        (unbendCap lo tr capG Y N)) ℓG0.2.1 (SelWord.move 1 ((A.den (A.cat (A.take Y.length (A.move h σ))
          (A.cat ν τ))).take (foldWord lo tr Y N ++ foldDual lo tr Y N).length)) ++
      (A.den (A.cat (A.take Y.length (A.move h σ)) (A.cat ν τ))).drop
        (foldWord lo tr Y N ++ foldDual lo tr Y N).length
    rw [outSel_nil_target couponLetters _ _ _ ?_, List.nil_append]
    · rw [A.den_cat, A.den_cat, hτ, List.length_append, lenY, lenD, ← List.append_assoc,
        List.drop_left' (by rw [List.length_append, lenTakeA, lenν])]
    · rw [SelWord.letters_move, SelWord.letters_take, A.den_cat, A.den_cat, SelWord.letters_append,
        SelWord.letters_append, A.den_take, A.den_move, hσ, SelWord.letters_take, hmove, hνl, ← lenY,
        List.take_left' rfl, ← List.append_assoc, List.take_left' (by simp [lenY, lenD])]
  have hκ : ∀ ℓ2 : Expr.Labels R.Perms R.readerCount (Expr.tensor
      (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
      (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))), HEq ℓU.2.2 ℓ2 →
      A.den (A.cat (A.take Y.length (A.move h σ)) ν) =
        outSel couponOut (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) ℓ2.2.1.2.1
          ((A.den (A.cat (A.take Y.length (A.move h σ)) (A.cat ν τ))).take (Y.length + Y.length)) := by
    intro ℓ2 h2
    have h2G : ℓ2 = ℓG0 := eq_of_heq (h2.symm.trans hgG)
    subst h2G
    refine (RecordDatum.outSel_readsLabelsOf couponOut _ _ hκt _ ?_).symm
    rw [SelWord.letters_take, A.den_cat, A.den_cat, SelWord.letters_append, SelWord.letters_append, A.den_take,
      A.den_move, hσ, SelWord.letters_take, hmove, hνl, ← lenY, List.take_left' rfl, ← List.append_assoc,
      List.take_left' (by simp [lenY, lenD])]
  unfold trUE
  refine unbendE_rep W couponLetters hbank Y N hcapY (trNestW lo cl tr tp tin tout cupG Y N)
    (forced_trNestW hFcup natural Y N hY)
    (lineExpr_trBent (tr := tr) (tp := tp) (tin := tin) (tout := tout) Y N hlF hcupY).1 hidY hidX _ _ ?_
    (hrc _) ℓU hcU hκ h σ su hσ eu hμ sv ev hsvU col
  intro ℓB' hcB' h' σ' su' hσ' eu' sv' hsv'μ ev' hsv'' c
  refine bentE_spec_on W ML couponLetters hFcup natural hgateE hidE hreadT hbank Y N hY hlF hcupY hSB hidN ℓB' hcB' h'
    σ'
    su' hσ' eu' (A.cat ν τ) sv' ?_ ev' hsv'' c
  rw [← hsv'μ, A.den_drop, A.den_cat (A.take Y.length (A.move h σ)) (A.cat ν τ), List.drop_left' lenTakeA]

end HandleSpec

/-! ## The rows of the transport read are those of the fold -/

section Tie

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}

/-- **The term of a consistent reader is the opened reader at its slot.** -/
theorem termOf_read_of (a : Fin R.letters)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.read (S := R.signature) a))
    (hc : R.ConsistentNode laws (Expr.read a) ℓ) :
    R.termOf laws (Expr.read a) ℓ = oreadsAt laws [a] (fun _ => ℓ.2.val) := by
  rw [termOf_read_eq laws a ℓ, ite_eq_left (show ℓ.1 = 1 from hc)]
  refine eq_of_atUnit laws (R.leftLinear_leftExtend laws _) (obimod_oreadsAt laws _ _).1 ?_
  rw [atUnit_oreadsAt, oreader, atUnit_leftExtend]
  have hsel : R.selAt laws [a] (fun _ => ℓ.2.val) = firstOn (R.readerAt a ℓ.2.val) Unit := by
    change firstOn _ _ * passOn _ (1 : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) = _
    rw [passOn_one, Matrix.mul_one]
  rw [hsel]
  ext ⟨b, y, ⟨⟩⟩ ⟨c, z, ⟨⟩⟩
  simp [firstOn, RecordDatum.wordReader, RecordDatum.readerAt]

/-- **The selection of a word absorbs a reader of its first letter beside the identity of the rest**, when the first
letter is selected at the slot of the reader. -/
theorem ocomp_oreadsAt_readFirst (a : Fin R.letters) (w : List (Fin R.letters)) (j : ℕ) (r : ℕ → ℕ) (hr : r 0 = j) :
    ocomp laws (oreadsAt laws (a :: w) r) (otensor laws (oreadsAt laws [a] fun _ => j) (oid laws w)) =
      oreadsAt laws (a :: w) r := by
  have hsplit : oreadsAt laws (a :: w) r =
      otensor laws (oreadsAt laws [a] r) (oreadsAt laws w fun k => r (k + 1)) := by
    rw [← oreadsAt_append]
    refine oreadsAt_congr laws _ fun k _ => ?_
    unfold RecordDatum.appendPos
    simp only [List.length_singleton]
    split_ifs with hk
    · rfl
    · show r k = r (k - 1 + 1)
      rw [Nat.sub_add_cancel (by omega)]
  rw [hsplit, otensor_ocomp_obimod laws _ _ _ _ (obimod_oreadsAt laws _ _) (obimod_oreadsAt laws _ _),
    ocomp_oid_right, ocomp_oreadsAt_agree laws _ fun k hk => ?_]
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  exact hr

/-- **The selection of the output of a transport read absorbs its bounded read** when the first letter is selected at
the slot of the reader (Lemma 14.37): read at its output, the transport read is the transport. -/
theorem selAt_mul_unitOf_transportReadS (Y : Word) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (transportReadS lo cl tr tp tin tout Y N))
    (hc : R.ConsistentNode laws (transportReadS lo cl tr tp tin tout Y N) ℓ) (r : ℕ → ℕ)
    (hr : r 0 = ℓ.2.2.2.1.2.2.2.val) :
    R.selAt laws (cl (trW tr Y N) :: foldWord lo tr Y N) r * R.unitOf laws (transportReadS lo cl tr tp tin tout Y N) ℓ =
      R.selAt laws (cl (trW tr Y N) :: foldWord lo tr Y N) r *
        R.unitOf laws (transportFoldS lo cl tr tp tin tout Y N) ℓ.2.1 := by
  have hcG := hc.2.1
  have hcB := hcG.1
  -- the bounded read beside the identity of `Y`, on the output word of the transport
  have hGt : R.termOf laws (u := cl (trW tr Y N) :: foldWord lo tr Y N) (v := cl (trW tr Y N) :: foldWord lo tr Y N)
      (Expr.tensor (boundedRead (S := R.signature) (cl (trW tr Y N))) (Expr.id (foldWord lo tr Y N))) ℓ.2.2 =
      otensor laws (oreadsAt laws [cl (trW tr Y N)] fun _ => ℓ.2.2.2.1.2.2.2.val) (oid laws (foldWord lo tr Y N)) := by
    rw [termOf_tensor_of laws _ _ _ hcG, termOf_id_of laws _ _ hcG.2.1]
    show otensor laws (R.termOf laws (Expr.comp _ _) ℓ.2.2.2.1) (oid laws (foldWord lo tr Y N)) = _
    rw [termOf_comp_of laws _ _ _ hcB, termOf_id_of laws _ _ hcB.1, termOf_read_of _ _ hcB.2.1, ocomp_oid_right]
  have habs := congrArg (atUnit (R.regAlgebra laws))
    (ocomp_oreadsAt_readFirst (laws := laws) (cl (trW tr Y N)) (foldWord lo tr Y N) _ r hr)
  rw [ocomp, atUnit_compNode, atUnit_oreadsAt] at habs
  have hG : R.selAt laws (cl (trW tr Y N) :: foldWord lo tr Y N) r *
      R.unitOf laws (u := cl (trW tr Y N) :: foldWord lo tr Y N) (v := cl (trW tr Y N) :: foldWord lo tr Y N)
        (Expr.tensor (boundedRead (S := R.signature) (cl (trW tr Y N))) (Expr.id (foldWord lo tr Y N))) ℓ.2.2 =
      R.selAt laws (cl (trW tr Y N) :: foldWord lo tr Y N) r := by
    change R.selAt laws _ r * atUnit (R.regAlgebra laws) (R.termOf laws _ ℓ.2.2) = _
    rw [hGt]
    exact habs
  have hU : R.unitOf laws (transportReadS lo cl tr tp tin tout Y N) ℓ =
      R.unitOf laws (u := cl (trW tr Y N) :: foldWord lo tr Y N) (v := cl (trW tr Y N) :: foldWord lo tr Y N)
        (Expr.tensor (boundedRead (S := R.signature) (cl (trW tr Y N))) (Expr.id (foldWord lo tr Y N))) ℓ.2.2 *
        R.unitOf laws (transportFoldS lo cl tr tp tin tout Y N) ℓ.2.1 :=
    R.unitOf_comp laws (u := foldWord lo tr Y N ++ [cl N]) (v := cl (trW tr Y N) :: foldWord lo tr Y N)
      (w := cl (trW tr Y N) :: foldWord lo tr Y N) (transportFoldS lo cl tr tp tin tout Y N)
      (Expr.tensor (boundedRead (S := R.signature) (cl (trW tr Y N))) (Expr.id (foldWord lo tr Y N))) ℓ hc
  rw [hU, ← Matrix.mul_assoc, hG]

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}

/-- **The rows of a transport read are the rows of the transport** at every output selected word whose first letter
is at the slot of the bounded read (Lemma 14.37). -/
theorem WordLines.fullRowOf_transportReadS (W : WordLines M) (Y : Word) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (transportReadS lo cl tr tp tin tout Y N))
    (hc : R.ConsistentNode laws (transportReadS lo cl tr tp tin tout Y N) ℓ) (h : R.Perms) (su sv : SelWord R)
    (eu : su.letters = foldWord lo tr Y N ++ [cl N]) (ev : sv.letters = cl (trW tr Y N) :: foldWord lo tr Y N)
    (hsv : R.posOf sv 0 = ℓ.2.2.2.1.2.2.2.val) (c : Fin M.blocks) :
    W.fullRowOf hsize (transportReadS lo cl tr tp tin tout Y N) ℓ h su sv eu ev c =
      W.fullRowOf hsize (transportFoldS lo cl tr tp tin tout Y N) ℓ.2.1 h su sv eu ev c := by
  refine W.fullRowOf_congr_selOut hsize h su sv eu ev ?_ c
  rw [selAt_mul_unitOf_transportReadS Y N ℓ hc (R.posOf sv) hsv]

end Tie

end SymPlGH.Evaluation.Odd.Record
