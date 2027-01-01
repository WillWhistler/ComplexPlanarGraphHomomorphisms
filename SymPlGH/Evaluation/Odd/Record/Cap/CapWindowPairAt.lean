module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictPathInv
public import SymPlGH.Evaluation.Odd.Record.WindowKernelProgram

/-!
# The printed pair transported along the left word

Theorem 15.20 (the block densities are actual normalized projection states on finitely many rays; under a slot
move the reading is transported by precomposition with the inverse automorphism), Lemma 15.23 (the window before a
cap), Lemma 15.17 (the transport through a piece, `h Y = Y k`), Lemma 15.24 (one common index set, each block tagged
by its member; the transport lookups).

The block numbers of a pair printed at an atom are moved along a word of pieces by a finite automaton whose state is a
block number, a stored block being tagged by its member: one step through a piece `c` replaces a stored block `b` by
the stored block at the atom that `c` reaches from the member of `b` whose ray is the reading there of the inverse
transport through `c` of the state of `b` (`StoredTable.pathInvStep`, the inverse of the lookup), the fitting blocks
being kept (`StoredTable.fitPathInvStep`). On the blocks of a verification datum numbered by the fitted table this is
`VerShared.blockStepOf`, and the automaton along a word is the fold of the steps (`blockPath`).

The pair printed before the `j`-th cap of `m ; c` at block indices is the word of pieces that a selection reads on `m`,
the blocks of the vertices of `m` and the first `j` blocks of the caps of `c` (`VerShared.selPrefixRaw`); the
pair at an atom `a` transported along a word `L` is that pair at the indices of `a` with every block number moved by
the automaton along `L` (`VerShared.windowPairSel`). For the selection of the tree states by the readers it is
the transported pair `windowPairAt` of the indices (`windowPairSel_treeSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (RawProductPair)
open RecordDatum

/-- **The automaton of the block numbers along a word**: the fold of the one-piece steps. -/
def blockPath {n m : ℕ} (step : Fin n → Fin m → Fin m) (Lw : List (Fin n)) (b : Fin m) : Fin m :=
  Lw.foldl (fun b c => step c b) b

/-- The block path along `c :: Lw` from `b` is the block path along `Lw` from the step of `c` at
    `b`. -/
theorem blockPath_cons {n m : ℕ} (step : Fin n → Fin m → Fin m) (c : Fin n) (Lw : List (Fin n)) (b : Fin m) :
    blockPath step (c :: Lw) b = blockPath step Lw (step c b) :=
  rfl

namespace RecordDatum

namespace WholeLifts

namespace StoredTable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd} {sp : Fin p → ℕ} {par : W.Atom → Fin p → ℕ → ZMod 2}
  {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e} {bound : ℕ} {F : W.Atom → Prop}
  (T : W.StoredTable CL X Ch sp par ρ bound F)

/-- **One step of the inverse transport of a stored block** (Section 15): through a piece `c` live at
the member of `b`, the stored block at the atom `c` reaches whose ray is the reading there of the inverse transport
through `c` of the state of `b`; `b` itself when `c` is dead at its member. -/
def pathInvStep (c : Fin p) (b : Fin T.count) : Fin T.count :=
  match W.reach rd c (T.member b) with
  | some k => T.pathInv [c] k b
  | none => b

/-- If the piece `c` reaches the atom `k` from the member of `b`, the inverse path step at `c` and
    `b` is the inverse path along `[c]` at `k`. -/
theorem pathInvStep_of_reach {c : Fin p} {b : Fin T.count} {k : W.Atom} (h : W.reach rd c (T.member b) = some k) :
    T.pathInvStep c b = T.pathInv [c] k b := by
  unfold pathInvStep
  rw [h]

/-- **One step on the fitted table**: the step of the stored blocks, the identity on the fitting blocks. -/
def fitPathInvStep (c : Fin p) (b : Fin T.fitCount) : Fin T.fitCount :=
  Fin.addCases (motive := fun _ => Fin T.fitCount)
    (fun b' => Fin.castAdd (Fintype.card (BoundedWord p bound)) (T.pathInvStep c b')) (fun i => Fin.natAdd T.count i) b

/-- The fitted inverse path step at a block is the inverse path step, cast into the larger range. -/
theorem fitPathInvStep_castAdd (c : Fin p) (b : Fin T.count) :
    T.fitPathInvStep c (Fin.castAdd (Fintype.card (BoundedWord p bound)) b) =
      Fin.castAdd (Fintype.card (BoundedWord p bound)) (T.pathInvStep c b) :=
  Fin.addCases_left b

/-- The fitted inverse path step fixes the indices of bounded words. -/
theorem fitPathInvStep_natAdd (c : Fin p) (i : Fin (Fintype.card (BoundedWord p bound))) :
    T.fitPathInvStep c (Fin.natAdd T.count i) = Fin.natAdd T.count i :=
  Fin.addCases_right i

/-- The fold of the steps on the fitted table keeps the stored blocks among the stored blocks. -/
theorem foldl_fitPathInvStep_castAdd (Lw : List (Fin p)) (b : Fin T.count) :
    Lw.foldl (fun b c => T.fitPathInvStep c b) (Fin.castAdd (Fintype.card (BoundedWord p bound)) b) =
      Fin.castAdd (Fintype.card (BoundedWord p bound)) (Lw.foldl (fun b c => T.pathInvStep c b) b) := by
  induction Lw generalizing b with
  | nil => rfl
  | cons c Lw ih =>
    rw [List.foldl_cons, List.foldl_cons, fitPathInvStep_castAdd]
    exact ih _

omit T in
/-- **Two states at an atom read as the density of one coefficient function on equal words are equal.** -/
theorem heq_of_op_density {k : W.Atom} (hρk : (ρ k).Laws) {M M' : List (Fin p)} (hMM : M = M') (co : List ℕ → ℂ)
    {x : R.OMap [] (W.wword (M.map Ch.ty))} {y : R.OMap [] (W.wword (M'.map Ch.ty))}
    (hx : W.NeutralAt k (U := []) x) (hy : W.NeutralAt k (U := []) y)
    (hxo : (ρ k).op M x = vecMulVec (fun s : WordIdx sp M => co (wordIdxNats s))
      (Star.star fun s : WordIdx sp M => co (wordIdxNats s)))
    (hyo : (ρ k).op M' y = vecMulVec (fun s : WordIdx sp M' => co (wordIdxNats s))
      (Star.star fun s : WordIdx sp M' => co (wordIdxNats s))) :
    HEq x y := by
  subst hMM
  exact heq_of_eq ((ρ k).op_injective hρk M hx hy (hxo.trans hyo.symm))

omit T in
/-- The reading of an inverse transport is carried along equal words and equal states. -/
theorem op_transportPathInv_congr {k : W.Atom} (Lw : List (Fin p)) {M M' : List (Fin p)} (hMM : M = M')
    {x : R.OMap [] (W.wword (M.map Ch.ty))} {y : R.OMap [] (W.wword (M'.map Ch.ty))} (hxy : HEq x y)
    (co : List ℕ → ℂ)
    (h : (ρ k).op M' (W.transportPathInv Ch (U := []) Lw y) =
      vecMulVec (fun s : WordIdx sp M' => co (wordIdxNats s)) (Star.star fun s : WordIdx sp M' => co (wordIdxNats s))) :
    (ρ k).op M (W.transportPathInv Ch (U := []) Lw x) =
      vecMulVec (fun s : WordIdx sp M => co (wordIdxNats s))
        (Star.star fun s : WordIdx sp M => co (wordIdxNats s)) := by
  subst hMM
  cases hxy
  exact h

/-- **The reading of the state of a stored block at its member is the density of its coefficients.** -/
theorem op_state (hW : W.Laws) (hρ : ∀ e, F e → (ρ e).Laws) (b : Fin T.count) :
    (ρ (T.member b)).op (T.sites b) (T.state b) =
      vecMulVec (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s))
        (Star.star fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s)) := by
  have hf : (fun s : WordIdx sp (T.sites b) => T.coeff b (wordIdxNats s)) =
      W.storedCol Ch (ρ (T.member b)) (T.sites b) (T.state b) := funext (T.coeff_eq b)
  rw [hf]
  exact (op_normProj hW (hρ _ (T.member_mem b)) (T.state_normProj b)).1

section Run

variable (hρ : ∀ e, F e → (ρ e).Laws) (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hrdb : ∀ a, R.OBimod laws (rd a))
  (hrdadj : ∀ a, oadj laws (rd a) = rd a) (hT : W.TransportStateLaws Ch)
  (neutral_inv : ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k →
    ∀ {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt e g →
      W.NeutralMap (W.transportPathInv Ch Lw g))
  (inv_transport : ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k →
    ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt k f →
      W.transportPathInv Ch Lw (W.transportPath Ch Lw f) = f)
  (transport_inv : ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k →
    ∀ {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt e g →
      W.transportPath Ch Lw (W.transportPathInv Ch Lw g) = g)

include hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv

/-- **Along the empty path a stored block is its own inverse transport.** -/
theorem pathInv_nil (b : Fin T.count) : T.pathInv [] (T.member b) b = b :=
  (T.pathInv_unique hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv [] (W.trm_nil rd _) rfl
    rfl (T.op_state hW hρ b)).symm

/-- **The inverse transport along a path is the inverse transport through its first piece followed by the inverse
transport along the rest** (Lemma 15.17: `τ_(c L)⁻¹ = τ_L⁻¹ τ_c⁻¹`, the stored block of the first step read at the atom
it reaches by faithfulness of the reading there). -/
theorem pathInv_cons (c : Fin p) (Lw : List (Fin p)) {k₁ k : W.Atom} {b : Fin T.count}
    (h1 : W.reach rd c (T.member b) = some k₁) (h2 : W.trm rd k₁ Lw = some k) (hk₁ : F k₁) (hk : F k) :
    T.pathInv Lw k (T.pathInv [c] k₁ b) = T.pathInv (c :: Lw) k b := by
  have hek1 : W.trm rd (T.member b) [c] = some k₁ := by
    rw [W.trm_cons, h1]
    rfl
  obtain ⟨hm₁, hs₁, -, hop₁⟩ :=
    T.pathInv_spec hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv [c] hek1 hk₁
  have hek2 : W.trm rd (T.member (T.pathInv [c] k₁ b)) Lw = some k := by
    rw [hm₁]
    exact h2
  obtain ⟨hm', hs', -, hop'⟩ :=
    T.pathInv_spec hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv Lw hek2 hk
  have hekc : W.trm rd (T.member b) (c :: Lw) = some k := by
    rw [W.trm_cons, h1]
    exact h2
  have hx : W.NeutralAt k₁ (U := []) (W.transportPathInv Ch (U := []) [c] (T.state b)) :=
    (normProj_transportPathInv hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv [c] hek1
      (T.state_normProj b)).neutralAt
  have hy : W.NeutralAt k₁ (U := []) (T.state (T.pathInv [c] k₁ b)) := by
    have h := (T.state_normProj (T.pathInv [c] k₁ b)).neutralAt
    rwa [hm₁] at h
  have hyo : (ρ k₁).op (T.sites (T.pathInv [c] k₁ b)) (T.state (T.pathInv [c] k₁ b)) =
      vecMulVec (fun s : WordIdx sp (T.sites (T.pathInv [c] k₁ b)) => T.coeff (T.pathInv [c] k₁ b) (wordIdxNats s))
        (Star.star fun s : WordIdx sp (T.sites (T.pathInv [c] k₁ b)) =>
          T.coeff (T.pathInv [c] k₁ b) (wordIdxNats s)) := by
    have h := T.op_state hW hρ (T.pathInv [c] k₁ b)
    rwa [hm₁] at h
  have hstate := heq_of_op_density (hρ k₁ hk₁) hs₁.symm (T.coeff (T.pathInv [c] k₁ b)) hx hy hop₁ hyo
  refine T.pathInv_unique hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv (c :: Lw) hekc hm'
    (hs'.trans hs₁) ?_
  exact op_transportPathInv_congr Lw hs₁.symm hstate _ hop'

/-- **The automaton of the steps computes the inverse transport along a path** (Section 15): from a
stored block at `e`, along a path reaching `k`, the fold of the one-piece steps is the stored block at `k` whose ray is
the reading there of the inverse transport of the state of the block. -/
theorem foldl_pathInvStep (hFa : ∀ (L' : List (Fin p)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    (Lw : List (Fin p)) {e k : W.Atom} {b : Fin T.count} (hb : T.member b = e)
    (hek : W.trm rd e Lw = some k) : Lw.foldl (fun b c => T.pathInvStep c b) b = T.pathInv Lw k b := by
  induction Lw generalizing e b with
  | nil =>
    rw [W.trm_nil, Option.some.injEq] at hek
    subst hek hb
    exact (T.pathInv_nil hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv b).symm
  | cons c Lw ih =>
    rw [W.trm_cons, Option.bind_eq_some_iff] at hek
    obtain ⟨k₁, hk₁, hrest⟩ := hek
    subst hb
    have hF₁ : F k₁ := hFa [c] (T.member_mem b) (by rw [W.trm_cons, hk₁]; rfl)
    have hF : F k := hFa Lw hF₁ hrest
    have hm₁ : T.member (T.pathInv [c] k₁ b) = k₁ :=
      T.pathInv_member hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv [c]
        (by rw [W.trm_cons, hk₁]; rfl) hF₁
    rw [List.foldl_cons, T.pathInvStep_of_reach hk₁, ih hm₁ hrest,
      T.pathInv_cons hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv c Lw hk₁ hrest hF₁ hF]

/-- **The inverse transport of a state read at the member of a stored block as its density** (the transport of a
printed block, Lemma 15.17 and Theorem 15.20): along a path from the member `e` of `b` reaching `k`, every state at
`e` on the word of `b` read at `e` as the density of the coefficients of `b` is the state of `b` (faithfulness of the
reading at `e`), so its inverse transport is read at `k` as the density of the stored block `pathInv`. -/
theorem op_transportPathInv_of_density (Lw : List (Fin p)) {e k : W.Atom} {b : Fin T.count} (hb : T.member b = e)
    (hek : W.trm rd e Lw = some k) (hk : F k) {M : List (Fin p)} (hM : M = T.sites b)
    {s : R.OMap [] (W.wword (M.map Ch.ty))} (hs : W.NeutralAt e (U := []) s)
    (hop : (ρ e).op M s = vecMulVec (fun w : WordIdx sp M => T.coeff b (wordIdxNats w))
      (Star.star fun w : WordIdx sp M => T.coeff b (wordIdxNats w))) :
    (ρ k).op M (W.transportPathInv Ch (U := []) Lw s) =
      vecMulVec (fun w : WordIdx sp M => T.coeff (T.pathInv Lw k b) (wordIdxNats w))
        (Star.star fun w : WordIdx sp M => T.coeff (T.pathInv Lw k b) (wordIdxNats w)) := by
  subst hb
  have hy : W.NeutralAt (T.member b) (U := []) (T.state b) := (T.state_normProj b).neutralAt
  have hstate := heq_of_op_density (hρ _ (T.member_mem b)) hM (T.coeff b) hs hy hop (T.op_state hW hρ b)
  exact op_transportPathInv_congr Lw hM hstate _
    (T.pathInv_spec hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv Lw hek hk).2.2.2

end Run

end StoredTable

end WholeLifts

end RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

section Step

variable {W : R.WholeLifts laws} {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
  {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd} {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
  {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin (par e) e} {bound : ℕ} {F : W.Atom → Prop}

/-- **One step of the automaton of the block numbers of the datum** (Section 15), the blocks of the
datum numbered by the fitted table of stored blocks through `ι`. -/
def blockStepOf (T : W.StoredTable CL X Ch V.spin par ρ bound F) (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (c : Fin V.pieces) (b : Fin V.blockCount) : Fin V.blockCount :=
  ι (T.fitPathInvStep c (ι.symm b))

/-- The automaton of the datum is the automaton of the fitted table read through `ι`. -/
theorem blockPath_blockStepOf (T : W.StoredTable CL X Ch V.spin par ρ bound F) (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (Lw : List (Fin V.pieces)) (b : Fin T.fitCount) :
    blockPath (V.blockStepOf T ι) Lw (ι b) = ι (Lw.foldl (fun b c => T.fitPathInvStep c b) b) := by
  induction Lw generalizing b with
  | nil => rfl
  | cons c Lw ih =>
    rw [blockPath_cons, List.foldl_cons, ← ih]
    unfold blockStepOf
    rw [Equiv.symm_apply_apply]

/-- **The automaton of the datum computes the inverse transport of a stored block along a path**
(Section 15): from a stored block at `e`, along a path reaching `k`, the automaton gives the stored block at `k`
whose ray is the reading there of the inverse transport of the state of the block. -/
theorem blockPath_stored (T : W.StoredTable CL X Ch V.spin par ρ bound F) (ι : Fin T.fitCount ≃ Fin V.blockCount)
    (hρ : ∀ e, F e → (ρ e).Laws) (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hrdb : ∀ a, R.OBimod laws (rd a))
    (hrdadj : ∀ a, oadj laws (rd a) = rd a) (hT : W.TransportStateLaws Ch)
    (neutral_inv : ∀ {Lw : List (Fin V.pieces)} {e k : W.Atom}, W.trm rd e Lw = some k →
      ∀ {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt e g →
        W.NeutralMap (W.transportPathInv Ch Lw g))
    (inv_transport : ∀ {Lw : List (Fin V.pieces)} {e k : W.Atom}, W.trm rd e Lw = some k →
      ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt k f →
        W.transportPathInv Ch Lw (W.transportPath Ch Lw f) = f)
    (transport_inv : ∀ {Lw : List (Fin V.pieces)} {e k : W.Atom}, W.trm rd e Lw = some k →
      ∀ {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt e g →
        W.transportPath Ch Lw (W.transportPathInv Ch Lw g) = g)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, F k → W.trm rd k L' = some k' → F k')
    (Lw : List (Fin V.pieces)) {e k : W.Atom} {b : Fin T.count} (hb : T.member b = e)
    (hek : W.trm rd e Lw = some k) :
    blockPath (V.blockStepOf T ι) Lw (ι (Fin.castAdd (Fintype.card (WholeLifts.BoundedWord V.pieces bound)) b)) =
      ι (Fin.castAdd (Fintype.card (WholeLifts.BoundedWord V.pieces bound)) (T.pathInv Lw k b)) := by
  rw [V.blockPath_blockStepOf T ι, T.foldl_fitPathInvStep_castAdd,
    T.foldl_pathInvStep hρ hA hW hrdb hrdadj hT neutral_inv inv_transport transport_inv hFa Lw hb hek]

end Step

/-- **The pair printed before the `j`-th cap at block indices** (Theorem 15.20 and Lemmas 15.23 and 15.24): the word of
pieces that the selection `sel` reads on the tree state, the blocks of its vertices at the indices `Jx`, and the blocks
of the first `j` caps at the indices `Jcx`; the empty pair off the expressions of a flat tree state and a cap system. -/
def selPrefixRaw
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin V.pieces)) (Jx Jcx : V.InputIdxFn) :
    (e : Expr R.signature [] []) → Expr.Labels R.Perms R.readerCount e → ℕ →
      RawProductPair V.pieceAlphabet V.blockCount
  | .comp (v := w) m c, ℓ, j => by
    classical
    exact if h : Bend.IsFlatTreeState m ∧ IsCapSystem c then
      truncPair (sel m ℓ.2.1,
        (treeBlockListP R.slotAct (fun n _ => Jx ⟨w, m, c, h.1, h.2, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n) m ℓ.2.1,
        capBlockListTwP (fun n _ => Jcx ⟨w, m, c, h.1, h.2, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n) c ℓ.2.2)) j
    else ([], ([], []))
  | _, _, _ => ([], ([], []))

/-- **The pair printed at an atom, transported along a word** (Lemmas 15.23 and 15.17; the window witness at the
atom reached along the word): the pair before the `j`-th cap at the indices of the atom `a`, every block number moved
by the automaton of the steps `step` along `Lw`. -/
def windowPairSel {Atom : Type}
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin V.pieces))
    (Jx Jcx : Atom → V.InputIdxFn) (step : Fin V.pieces → Fin V.blockCount → Fin V.blockCount) (a _k : Atom)
    (Lw : List (Fin V.pieces)) (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) (j : ℕ) :
    RawProductPair V.pieceAlphabet V.blockCount :=
  transportRaw (blockPath step Lw) (V.selPrefixRaw sel (Jx a) (Jcx a) e ℓ j)

/-- **The pair printed before the `j`-th cap of a flat tree state read on every letter followed by a cap system**: the
selected word, the blocks of the vertices and the first `j` blocks of the caps. -/
theorem selPrefixRaw_comp
    (sel : ∀ {w : List (Fin R.letters)} (m : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount m → List (Fin V.pieces)) (Jx Jcx : V.InputIdxFn)
    {w : List (Fin R.letters)} {t : Expr R.signature [] w} (ht : Bend.IsFlatTreeState t) {c : Expr R.signature w []}
    (hc : IsCapSystem c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ) :
    V.selPrefixRaw sel Jx Jcx (Expr.comp (Bend.readAll t) c) ℓ j =
      (sel (Bend.readAll t) ℓ.2.1, (treeBlockListP R.slotAct
        (fun n _ => Jx ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n) (Bend.readAll t) ℓ.2.1,
        (capBlockListTwP (fun n _ => Jcx ⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, ℓ.1, ℓ.2.1, ℓ.2.2⟩ n)
          c ℓ.2.2).take j)) := by
  rw [selPrefixRaw, dite_eq_left (show Bend.IsFlatTreeState (Bend.readAll t) ∧ IsCapSystem c from
    ⟨Bend.readAll_flat ht, hc⟩)]
  rfl


end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
open VerShared (blockStepOf blockPath_blockStepOf blockPath_stored selPrefixRaw windowPairSel selPrefixRaw_comp)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
