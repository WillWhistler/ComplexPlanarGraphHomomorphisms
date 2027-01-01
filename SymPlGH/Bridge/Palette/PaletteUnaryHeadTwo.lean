module

public import SymPlGH.Bridge.Palette.PaletteUnarySelectedPort
public import SymPlGH.Bridge.Palette.PaletteUnaryTail

/-!
# Repeated planar head collars retaining two ports

The selected-port collar at physical port zero closes the first port
and retains the remaining ports in their original order. Iterating it
closes a prefix while preserving the final two boundary positions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The selected-port collar at zero sends new port `j` to old port
`j + 1`, with no further cyclic rearrangement. -/
theorem selectedUnarySurvivor_zero (n : ℕ) (j : Fin n) :
    selectedUnarySurvivor n 0 j = j.succ := by
  rw [selectedUnarySurvivor_eq_add]
  apply Fin.ext
  have hj : j.val + 1 < n + 1 := by omega
  simp [hj]

/-- Closing old port zero inserts the contracted colour by `Fin.cons`.
All surviving ports keep their old relative order. -/
theorem selectedUnaryFill_zero (n : ℕ)
    (boundary : Fin n → Domain d) (x : Domain d) :
    selectedUnaryFill n 0 boundary x =
      Fin.cons x boundary := by
  funext port
  cases port using Fin.cases with
  | zero =>
      simp [selectedUnaryFill_port]
  | succ j =>
      rw [← selectedUnarySurvivor_zero n j,
        selectedUnaryFill_survivor]
      rw [selectedUnarySurvivor_zero]
      simp

/-- The selected-port collar at zero is an exact planar head cap. -/
theorem actualBoundaryValues_unaryCollarFirst
    (palette : Palette F d) (n : ℕ)
    (word : Fin (n + 1) → Bool)
    (tensor : (Fin (n + 1) → Domain d) → F)
    (probe : Domain d → F)
    (htensor : tensor ∈
      actualBoundaryValues palette (n + 1) word)
    (hprobe : unaryBoundaryValue probe ∈
      actualBoundaryValues palette 1 ![!word 0]) :
    (fun boundary : Fin n → Domain d =>
      ∑ x : Domain d,
        tensor (Fin.cons x boundary) * probe x) ∈
      actualBoundaryValues palette n
        (fun j => word j.succ) := by
  have h := actualBoundaryValues_selectedUnaryContraction
    palette n word 0 tensor probe htensor hprobe
  have hword : selectedUnaryWord n 0 word =
      (fun j => word j.succ) := by
    funext j
    rw [selectedUnaryWord, selectedUnarySurvivor_zero]
  have hvalue : selectedUnaryContraction n 0 tensor probe =
      (fun boundary : Fin n → Domain d =>
        ∑ x : Domain d,
          tensor (Fin.cons x boundary) * probe x) := by
    funext boundary
    simp only [selectedUnaryContraction,
      selectedUnaryFill_zero]
  simpa only [hword, hvalue] using h

/-- A head port in a boundary containing `n` head ports and two
surviving final ports. -/
def twoPortHead (n : ℕ) (j : Fin n) : Fin (n + 2) :=
  ⟨j.val, by omega⟩

/-- One of the two final boundary ports after the head prefix. -/
def twoPortLast (n : ℕ) (j : Fin 2) : Fin (n + 2) :=
  ⟨n + j.val, by omega⟩

/-- A complete physical assignment assembled from the closed head
ports and the retained last two ports. -/
def twoPortFillHead (n : ℕ)
    (boundary : Fin 2 → Domain d)
    (internal : Fin n → Domain d) :
    Fin (n + 2) → Domain d := fun port =>
  if h : port.val < n then internal ⟨port.val, h⟩
  else boundary ⟨port.val - n, by omega⟩

/-- The two-port fill takes the value `internal j` at head position `j`. -/
@[simp] theorem twoPortFillHead_head (n : ℕ)
    (boundary : Fin 2 → Domain d)
    (internal : Fin n → Domain d)
    (j : Fin n) :
    twoPortFillHead n boundary internal (twoPortHead n j) =
      internal j := by
  simp [twoPortFillHead, twoPortHead, j.isLt]

/-- The two-port fill takes the value `boundary j` at last position `j`. -/
@[simp] theorem twoPortFillHead_last (n : ℕ)
    (boundary : Fin 2 → Domain d)
    (internal : Fin n → Domain d)
    (j : Fin 2) :
    twoPortFillHead n boundary internal (twoPortLast n j) =
      boundary j := by
  have hnot : ¬ n + j.val < n := by omega
  simp [twoPortFillHead, twoPortLast, hnot]

/-- Inserting the first internal colour commutes with assembling the
complete physical assignment. -/
theorem twoPortFillHead_cons (n : ℕ)
    (boundary : Fin 2 → Domain d)
    (internal : Fin n → Domain d)
    (first : Domain d) :
    twoPortFillHead (n + 1) boundary
      (Fin.cons first internal) =
    Fin.cons first (twoPortFillHead n boundary internal) := by
  funext port
  cases port using Fin.cases with
  | zero =>
      simp [twoPortFillHead]
  | succ port =>
      by_cases hhead : port.val < n
      · have hhead' : port.succ.val < n + 1 := by
          simp only [Fin.val_succ]
          omega
        simp only [twoPortFillHead, hhead, hhead',
          dite_true, Fin.cons_succ]
        rfl
      · have hhead' : ¬ port.succ.val < n + 1 := by
          simp only [Fin.val_succ]
          omega
        simp only [twoPortFillHead, hhead, hhead',
          dite_false, Fin.cons_succ]
        congr 1
        exact Fin.ext (by simp only [Fin.val_succ]; omega)

/-- Contract a prefix from its first port onward, keeping the final
two ordered ports. -/
def contractBeforeTwo : (n : ℕ) →
    ((Fin (n + 2) → Domain d) → F) →
    (Fin n → Domain d → F) →
    ((Fin 2 → Domain d) → F)
  | 0, tensor, _ => tensor
  | n + 1, tensor, probes =>
      contractBeforeTwo n
        (fun assignment => ∑ x : Domain d,
          tensor (Fin.cons x assignment) * probes 0 x)
        (fun j => probes j.succ)

/-- Recursive head collars equal the direct assignment sum over all
closed head ports, with exact scalar one. -/
theorem contractBeforeTwo_eq_sum
    (n : ℕ)
    (tensor : (Fin (n + 2) → Domain d) → F)
    (probes : Fin n → Domain d → F)
    (boundary : Fin 2 → Domain d) :
    contractBeforeTwo n tensor probes boundary =
      ∑ internal : Fin n → Domain d,
        (∏ j : Fin n, probes j (internal j)) *
          tensor (twoPortFillHead n boundary internal) := by
  classical
  induction n with
  | zero =>
      have hfill (internal : Fin 0 → Domain d) :
          twoPortFillHead 0 boundary internal = boundary := by
        funext j
        simp [twoPortFillHead]
      simp [contractBeforeTwo, hfill]
  | succ n ih =>
      let tensor' : (Fin (n + 2) → Domain d) → F :=
        fun assignment => ∑ x : Domain d,
          tensor (Fin.cons x assignment) * probes 0 x
      let probes' : Fin n → Domain d → F :=
        fun j => probes j.succ
      have hprod (internal : Fin n → Domain d)
          (x : Domain d) :
          (∏ j : Fin (n + 1),
            probes j ((Fin.cons x internal :
              Fin (n + 1) → Domain d) j)) =
            probes 0 x *
              (∏ j : Fin n,
                probes j.succ (internal j)) := by
        rw [Fin.prod_univ_succ]
        simp
      let e : ((Fin n → Domain d) × Domain d) ≃
          (Fin (n + 1) → Domain d) :=
        (Equiv.prodComm _ _).trans
          (Fin.consEquiv (fun _ => Domain d))
      calc
        contractBeforeTwo (n + 1) tensor probes boundary =
            contractBeforeTwo n tensor' probes' boundary := rfl
        _ = ∑ internal : Fin n → Domain d,
              (∏ j : Fin n,
                probes j.succ (internal j)) *
              (∑ x : Domain d,
                tensor (Fin.cons x
                    (twoPortFillHead n boundary internal)) *
                  probes 0 x) := by
            exact ih tensor' probes' |>.trans (by rfl)
        _ = ∑ internal : Fin n → Domain d,
              ∑ x : Domain d,
                (probes 0 x *
                  (∏ j : Fin n,
                    probes j.succ (internal j))) *
                  tensor (twoPortFillHead (n + 1) boundary
                    (Fin.cons x internal)) := by
            apply Finset.sum_congr rfl
            intro internal _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            rw [twoPortFillHead_cons]
            ring
        _ = ∑ internal : Fin (n + 1) → Domain d,
              (∏ j : Fin (n + 1),
                probes j (internal j)) *
                tensor (twoPortFillHead (n + 1)
                  boundary internal) := by
            calc
              _ = ∑ pair : (Fin n → Domain d) × Domain d,
                    (∏ j : Fin (n + 1),
                      probes j ((e pair) j)) *
                      tensor (twoPortFillHead (n + 1)
                        boundary (e pair)) := by
                  rw [Fintype.sum_prod_type]
                  apply Finset.sum_congr rfl
                  intro internal _
                  apply Finset.sum_congr rfl
                  intro x _
                  change
                    (probes 0 x *
                      (∏ j : Fin n,
                        probes j.succ (internal j))) *
                      tensor (twoPortFillHead (n + 1) boundary
                        (Fin.cons x internal)) =
                    (∏ j : Fin (n + 1),
                      probes j ((Fin.cons x internal :
                        Fin (n + 1) → Domain d) j)) *
                      tensor (twoPortFillHead (n + 1) boundary
                        (Fin.cons x internal))
                  rw [hprod]
              _ = _ := by
                  exact Fintype.sum_equiv e
                    (fun pair =>
                      (∏ j : Fin (n + 1),
                        probes j ((e pair) j)) *
                        tensor (twoPortFillHead (n + 1)
                          boundary (e pair)))
                    (fun internal =>
                      (∏ j : Fin (n + 1),
                        probes j (internal j)) *
                        tensor (twoPortFillHead (n + 1)
                          boundary internal))
                    (by intro pair; rfl)

/-- Iterated genuine head collars keep the final two ports on an
actual outer-plane palette boundary. -/
theorem actualBoundaryValues_contractBeforeTwo
    (palette : Palette F d) :
    ∀ (n : ℕ) (word : Fin (n + 2) → Bool)
      (tensor : (Fin (n + 2) → Domain d) → F)
      (probes : Fin n → Domain d → F),
      tensor ∈ actualBoundaryValues palette (n + 2) word →
      (∀ j : Fin n,
        unaryBoundaryValue (probes j) ∈
          actualBoundaryValues palette 1
            ![!word (twoPortHead n j)]) →
      contractBeforeTwo n tensor probes ∈
        actualBoundaryValues palette 2
          (fun j => word (twoPortLast n j)) := by
  intro n
  induction n with
  | zero =>
      intro word tensor probes htensor _
      have hword :
          (fun j : Fin 2 => word (twoPortLast 0 j)) =
            word := by
        funext j
        congr 1
        exact Fin.ext (by simp [twoPortLast])
      simpa only [contractBeforeTwo, hword] using htensor
  | succ n ih =>
      intro word tensor probes htensor hprobes
      let tailWord : Fin (n + 2) → Bool :=
        fun j => word j.succ
      have hfirst : unaryBoundaryValue (probes 0) ∈
          actualBoundaryValues palette 1 ![!word 0] := by
        have hindex :
            twoPortHead (n + 1) (0 : Fin (n + 1)) =
              0 := Fin.ext rfl
        simpa only [hindex] using hprobes 0
      have hclosed :
          (fun assignment : Fin (n + 2) → Domain d =>
            ∑ x : Domain d,
              tensor (Fin.cons x assignment) * probes 0 x) ∈
          actualBoundaryValues palette (n + 2) tailWord :=
        actualBoundaryValues_unaryCollarFirst palette
          (n + 2) word tensor (probes 0) htensor hfirst
      have hremaining (j : Fin n) :
          unaryBoundaryValue (probes j.succ) ∈
            actualBoundaryValues palette 1
              ![!tailWord (twoPortHead n j)] := by
        have hindex :
            (twoPortHead n j).succ =
              twoPortHead (n + 1) j.succ := Fin.ext rfl
        simpa only [tailWord, hindex] using hprobes j.succ
      have h := ih tailWord _ (fun j => probes j.succ)
        hclosed hremaining
      have hlast (j : Fin 2) :
          (twoPortLast n j).succ =
            twoPortLast (n + 1) j := by
        apply Fin.ext
        dsimp [twoPortLast]
        omega
      simpa only [contractBeforeTwo, tailWord, hlast]
        using h

end SymPlGH.Bridge
