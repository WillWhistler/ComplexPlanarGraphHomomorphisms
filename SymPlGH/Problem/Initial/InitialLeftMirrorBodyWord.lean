module

public import SymPlGH.Problem.Initial.InitialLeftMirrorBody

/-!
# The full signed output of the original left split chain

Read the output at the original counted arms. The copied host
rails occur in primal-then-dual order at each original arm.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.RightCarryLabel SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData L) (MR : NativeBankShoreData Q)
  (C : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (base : NativeSourceUnit period phasePeriod) (hadamard : D.presentation.complexMatrix.IsHadamard)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a) (m : ℕ)

local notation "pal" => D.transpose.residuePalette
local notation "Label" => RightCarryLabel period phasePeriod
local notation "Body" => LeftMirrorBody ML MR C base
local notation "enc[" t "]" => ((C.carryRosterAt ML MR base).encoding t)
local notation "split[" i "]" => tailSplitNode divides twoPower base m i

/-- The exact based signed original arm followed by its two
physical copied host rails. -/
def leftMirrorArmWithHostWord (tag : Label) : List (Bool × (pal).PortCurrent) :=
  (List.ofFn fun j => ((enc[tag]).word j,(enc[tag]).currents j)) ++ [(true,1),(true,-1)]

/-- The signed port word of a body. -/
def leftMirrorBodyPortWord {tag : Label} (B : Body tag) :=
  List.ofFn fun j => (B.word j,B.currents j)

private theorem movedWord {a b : Label} (same : a = b) (B : Body a) :
    C.leftMirrorBodyPortWord ML MR base (same ▸ B : Body b) = C.leftMirrorBodyPortWord ML MR base B := by
  cases same
  rfl

omit [Nonempty (Fin q)] in
private theorem appendWord {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool)
    (p : Fin a → (pal).PortCurrent) (t : Fin b → (pal).PortCurrent) :
    List.ofFn (fun j => (Fin.append u v j,Fin.append p t j)) =
      List.ofFn (fun j => (u j,p j)) ++ List.ofFn (fun j => (v j,t j)) := by
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp only [Fin.append_left,Fin.append_right]

private theorem leafWord (tag : Label) :
    C.leftMirrorBodyPortWord ML MR base (C.leftMirrorBodyLeaf ML MR base hadamard tag) =
      C.leftMirrorArmWithHostWord ML MR base tag := by
  change (List.ofFn fun j => (Fin.append (enc[tag]).word (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)) j,
    Fin.append (enc[tag]).currents (Fin.append (fun _ : Fin 1 => 1) (fun _ : Fin 1 => -1)) j)) = _
  rw [appendWord,leftMirrorArmWithHostWord]
  rfl

private theorem joinedWord (s : Adjacent period phasePeriod) (first : Body s.val.1) (rest : Body s.val.2) :
    C.leftMirrorBodyPortWord ML MR base (C.leftMirrorBodyJoin ML MR base s first rest) =
      C.leftMirrorBodyPortWord ML MR base first ++ C.leftMirrorBodyPortWord ML MR base rest :=
  appendWord first.word rest.word first.currents rest.currents

private theorem intervalWord (leaf : ∀ tag, Body tag) (k i : ℕ) (fit : i+k+1 = m) :
    C.leftMirrorBodyPortWord ML MR base (C.leftMirrorBodyIntervalOf ML MR base divides twoPower m leaf k i fit) =
      (List.ofFn fun j : Fin (k+1) =>
        rightTailArmLabel divides twoPower base m (⟨i+j.val,by omega⟩ : Fin m)).flatMap
          (fun tag => C.leftMirrorBodyPortWord ML MR base (leaf tag)) := by
  induction k generalizing i with
  | zero =>
    rw [leftMirrorBodyIntervalOf,movedWord]
    have read : rightTailArmLabel divides twoPower base m (⟨i,by omega⟩ : Fin m) =
        endsAt divides twoPower base 1 := by
      rw [rightTailArmLabel,ite_eq_right (by change ¬ i+1 < m; omega)]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_zero,
        Nat.add_zero, read]
  | succ k ih =>
    rw [leftMirrorBodyIntervalOf,movedWord,joinedWord,ih (i+1) (by omega),List.ofFn_succ (n := k+1),List.flatMap_cons]
    have read : rightTailArmLabel divides twoPower base m (⟨i,by omega⟩ : Fin m) = (split[i]).val.1 := by
      rw [rightTailArmLabel,ite_eq_left (by change i+1 < m; omega)]
    have next : (fun j : Fin (k+1) =>
        rightTailArmLabel divides twoPower base m (⟨i+1+j.val,by omega⟩ : Fin m)) =
      fun j => rightTailArmLabel divides twoPower base m (⟨i+j.succ.val,by omega⟩ : Fin m) := by
      funext j
      apply congrArg (rightTailArmLabel divides twoPower base m)
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    simp only [Fin.val_zero,Nat.add_zero,next]
    exact congrArg (fun tag => C.leftMirrorBodyPortWord ML MR base (leaf tag) ++ _) read.symm

/-- Expand the literal selected arm outputs in their counted
order on the original left site. -/
theorem leftMirrorWholeBodyOf_word (leaf : ∀ tag, Body tag) (positive : 0 < m) :
    let B := C.leftMirrorWholeBodyOf ML MR base divides twoPower m leaf positive
    C.leftMirrorBodyPortWord ML MR base B =
      (List.ofFn (rightTailArmLabel divides twoPower base m)).flatMap
        (fun tag => C.leftMirrorBodyPortWord ML MR base (leaf tag)) := by
  intro B
  dsimp only [B,leftMirrorWholeBodyOf]
  rw [intervalWord]
  have size : m-1+1 = m := by omega
  congr 1
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using size
  intro j h₁ h₂
  simp only [List.getElem_ofFn,Nat.zero_add]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
