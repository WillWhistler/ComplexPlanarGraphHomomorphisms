module

public import SymPlGH.Problem.NativeRight.NativeRightInterleavedSplit
public import SymPlGH.Problem.NativeRight.NativeRightEntranceHostLeaf
public import SymPlGH.Problem.NativeRight.NativeRightTailArmPositions

/-!
# The right site body in its signed outer order

Every split emits its original old arm and consumes one copy of
the decoded host colour at the same black angle. The last
consecutive work pair supplies the final original arm and angle.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}

/-- The parallel composition of two marked operators has the sum of their edge counts. -/
theorem parallel_edgeCount (G : MarkedRectangularOperator R u v p q)
    (H : MarkedRectangularOperator R w z s t) :
    (G.parallel H).gadget.input.graph.val.edges.length =
      G.gadget.input.graph.val.edges.length + H.gadget.input.graph.val.edges.length := by
  rw [parallel_input,ResidueBoundaryGadget.disjointMarkedJoin,ResidueBoundaryGadget.joinMarkedSeam_edgeCount]
  rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.RightCarryLabel SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "pal" => D.residuePalette
local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a
local notation "site" => (fun _ : Fin 1 => true)
local notation "neutral" => (0 : Fin 1 → D.residuePalette.PortCurrent)
local notation "rail" => (fun _ : Fin 1 => false)
local notation "hostRails" => Fin.append rail rail
local notation "host_currents" => Fin.append (fun _ : Fin 1 => (1 : D.residuePalette.PortCurrent))
  (fun _ : Fin 1 => (-1 : D.residuePalette.PortCurrent))

/-- The original work pair is one encoded old arm followed by
its neutral host. The outside cut keeps every emitted slot. -/
structure RightSiteBodyRectangle (tag : Label) where
  arity : ℕ
  word : Fin arity → Bool
  currents : Fin arity → (pal).PortCurrent
  placed : MarkedRectangularOperator pal (Fin.append (enc[tag]).word site) word
    (Fin.append (enc[tag]).currents neutral) currents

def finishAt (tag : Label) : RightSiteBodyRectangle DL DR C tag :=
  ⟨_,_,_,(C.paidRightSuffixComparison DL DR tag).parallel C.rightEntranceHostLeaf⟩

def branchAt (s : Adjacent period phasePeriod)
    (rest : RightSiteBodyRectangle DL DR C s.val.2) : RightSiteBodyRectangle DL DR C (joined s) :=
  ⟨_,_,_,(C.interleavedRightSplit DL DR s).series ((C.finishAt DL DR s.val.1).placed.parallel rest.placed)⟩

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod) (m : ℕ)

local notation "now[" i "]" => endsAt divides twoPower last (m-i)
local notation "split[" i "]" => tailSplitNode divides twoPower last m i

theorem last_arm {i : ℕ} (fit : i + 1 = m) :
    endsAt divides twoPower last 1 = now[i] := by
  rw [show m-i = 1 by omega]

/-- The consecutive original split interval ending at the last
one-arm work pair, with a physical host leaf at every output. -/
def interleavedRightBody : (k i : ℕ) → i+k+1 = m → RightSiteBodyRectangle DL DR C now[i]
  | 0, i, fit =>
    last_arm divides twoPower last m fit ▸ C.finishAt DL DR (endsAt divides twoPower last 1)
  | k+1, i, fit =>
    let rest : RightSiteBodyRectangle DL DR C (split[i]).val.2 :=
      interleavedRightBody k (i+1) (by omega)
    tailSplitNode_parent divides twoPower last (m := m) (i := i) (by omega) ▸
      C.branchAt DL DR split[i] rest

/-- The original number of arms, including one, sets the exact
split and host-copy chain length. -/
def interleavedFullRightBody (positive : 0 < m) :
    RightSiteBodyRectangle DL DR C (endsAt divides twoPower last m) :=
  (Nat.sub_zero m) ▸ C.interleavedRightBody DL DR divides twoPower last m (m-1) 0 (by omega)

abbrev Word_nativeRightInterleavedBody := List (Bool × D.residuePalette.PortCurrent)

/-- One old arm's fine word and the two signed fine rails of the
host in their literal primal-then-dual order. -/
def rightArmWithHostWord (tag : Label) : Word_nativeRightInterleavedBody (D := D) :=
  (List.ofFn fun j => ((enc[tag]).word j,(enc[tag]).currents j)) ++ [(false,1),(false,-1)]

private def placedWord {tag : Label} (body : RightSiteBodyRectangle DL DR C tag) : Word_nativeRightInterleavedBody (D := D) :=
  List.ofFn fun j => (body.word j,body.currents j)

private theorem movedWord {a b : Label} (same : a = b) (body : RightSiteBodyRectangle DL DR C a) :
    C.placedWord DL DR (same ▸ body : RightSiteBodyRectangle DL DR C b) = C.placedWord DL DR body := by
  cases same
  rfl

omit [Nonempty (Fin q)] in
private theorem appendWord {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool)
    (p : Fin a → D.residuePalette.PortCurrent) (t : Fin b → D.residuePalette.PortCurrent) :
    List.ofFn (fun j => (Fin.append u v j,Fin.append p t j)) =
      List.ofFn (fun j => (u j,p j)) ++ List.ofFn (fun j => (v j,t j)) := by
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp only [Fin.append_left,Fin.append_right]

private theorem finishWord (tag : Label) :
    C.placedWord DL DR (C.finishAt DL DR tag) = C.rightArmWithHostWord DL DR tag := by
  change (List.ofFn fun j => (Fin.append (enc[tag]).word hostRails j,
    Fin.append (enc[tag]).currents host_currents j)) = _
  rw [appendWord,rightArmWithHostWord]
  rfl

private theorem branch_word (s : Adjacent period phasePeriod)
    (rest : RightSiteBodyRectangle DL DR C s.val.2) :
    C.placedWord DL DR (C.branchAt DL DR s rest) =
      C.rightArmWithHostWord DL DR s.val.1 ++ C.placedWord DL DR rest := by
  change (List.ofFn fun j => (Fin.append (C.finishAt DL DR s.val.1).word rest.word j,
    Fin.append (C.finishAt DL DR s.val.1).currents rest.currents j)) = _
  rw [appendWord,← finishWord]
  rfl

private theorem intervalWord (k i : ℕ) (fit : i+k+1 = m) :
    C.placedWord DL DR (C.interleavedRightBody DL DR divides twoPower last m k i fit) =
      (List.ofFn fun j : Fin (k+1) =>
        rightTailArmLabel divides twoPower last m (⟨i+j.val,by omega⟩ : Fin m)).flatMap
          (C.rightArmWithHostWord DL DR) := by
  induction k generalizing i with
  | zero =>
    rw [interleavedRightBody,movedWord,finishWord]
    have read : rightTailArmLabel divides twoPower last m (⟨i,by omega⟩ : Fin m) =
        endsAt divides twoPower last 1 := by
      rw [rightTailArmLabel,ite_eq_right (by change ¬ i+1 < m; omega)]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_zero,
        Nat.add_zero, read]
  | succ k ih =>
    rw [interleavedRightBody,movedWord,branch_word,ih (i+1) (by omega),List.ofFn_succ (n := k+1),List.flatMap_cons]
    have read : rightTailArmLabel divides twoPower last m (⟨i,by omega⟩ : Fin m) = (split[i]).val.1 := by
      rw [rightTailArmLabel,ite_eq_left (by change i+1 < m; omega)]
    have next : (fun j : Fin (k+1) =>
        rightTailArmLabel divides twoPower last m (⟨i+1+j.val,by omega⟩ : Fin m)) =
      fun j => rightTailArmLabel divides twoPower last m (⟨i+j.succ.val,by omega⟩ : Fin m) := by
      funext j
      apply congrArg (rightTailArmLabel divides twoPower last m)
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    simp only [Fin.val_zero,Nat.add_zero,read,next]

/-- The completed site's exact signed contour expands the original
arm order and puts the two physical host rails at each angle. -/
theorem interleavedFullRightBody_portWord (positive : 0 < m) :
    let body := C.interleavedFullRightBody DL DR divides twoPower last m positive
    (List.ofFn fun j => (body.word j,body.currents j)) =
      (List.ofFn (rightTailArmLabel divides twoPower last m)).flatMap (C.rightArmWithHostWord DL DR) := by
  intro body
  change C.placedWord DL DR body = _
  dsimp only [body,interleavedFullRightBody]
  rw [intervalWord]
  have size : m-1+1 = m := by omega
  congr 1
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using size
  intro j h₁ h₂
  simp only [List.getElem_ofFn,Nat.zero_add]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
