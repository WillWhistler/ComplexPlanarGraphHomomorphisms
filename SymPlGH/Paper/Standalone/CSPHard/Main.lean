module

public import SymPlGH.Paper.Standalone.CSPHard.Extract
public import SymPlGH.Paper.Standalone.CSPHard.Atoms
public import SymPlGH.Paper.Standalone.CSPHard.Frame

/-!
# Planar #CSP on a cube with tied Ising interactions: the proofs

Theorem 27.1 and Lemma 21.5. For a finite signature set
closed under conjugate reflection, `Pl-#CSP(atoms)` has atom access to
itself (`csp_atom_access`). If the frame of its binary gadgets is a tied Ising
family, this gives base access (`baseAccessTo_of_atoms`), and with the
matchgate extraction (`matchgate_extraction_to`), the cut binaries and the
factorization of plane networks every nonzero gadget is a matchgate product
over the tie classes (`tied_frame`). If the binary gadgets contain a strict
Ising interaction, the frame theorem gives the tie classes and the tied
frame (`exists_frame_of_half`), and the first case applies (`strictIsing`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone.CSPHard
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube)
open scoped ComplexConjugate

variable {e d : ℕ}

/-- The values of the atom tensors lie in the coefficient field. -/
theorem atomTensors_val (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) {n : ℕ} {f : Cycles.Tensor e}
    (hf : f ∈ atomTensors F cube atoms n) :
    ∀ l : List (Cube e), l.length = n → f l ∈ coeffField F := by
  obtain ⟨σ, -, -, rfl⟩ := hf
  intro l _
  unfold signatureTensor
  split
  · exact RingHom.mem_fieldRange.mpr ⟨_, rfl⟩
  · exact (coeffField F).zero_mem

/-- **Planar #CSP on a cube with a tied Ising frame**, hard side
(`TiedFrameStatement`). -/
theorem tied_frame : TiedFrameStatement := by
  intro F e d m cube grp atoms he hS mirror frame hframe nh n f hf hnz
  let pal := atomTensors F cube atoms
  have hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F := fun hf => atomTensors_val F cube atoms hf
  let C := PlaneClass.ofFrame F pal hS hpal frame hframe
  have base := baseAccessTo_of_atoms (cspPresentation F atoms) he F pal cube
    (csp_atom_access F cube atoms mirror) hS hpal grp frame hframe
  have hmg := matchgate_extraction_to (cspPresentation F atoms) nh grp C pal
    (fun _ _ => Iff.rfl) F rfl
    cube (fun _ => base) (cut_binaries C)
  exact C.prodMG_of_cut he (cut_binaries C) (fun _ => hmg (n + 1)) hf hnz

/-- **Planar #CSP on a cube with tied Ising interactions**, hard side
(`StrictIsingStatement`). -/
theorem strictIsing : StrictIsingStatement := by
  intro F e d cube atoms he hS mirror ⟨f, hf, c, r, hc, hc0, strict, read⟩ nh
  let pal := atomTensors F cube atoms
  have hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F := fun hf => atomTensors_val F cube atoms hf
  -- the normalized strict gadget and its exact table
  have hg : GenPal (coeffField F) pal 2 (fun l => c⁻¹ * f l) :=
    GenPal.smul c⁻¹ ((coeffField F).inv_mem hc) hf
  have hval : ∀ x y : Cube e, c⁻¹ * f [x, y] ∈ coeffField F := fun x y =>
    (GenFree.to_gen_mem (PumpOne.GenPal.to_gen_free' (fun _ : Fin e => ()) hg)).val hS hpal [x, y] rfl
  choose A hA using fun x y => RingHom.mem_fieldRange.mp (hval x y)
  let Am : CubeMatrix e F.K := fun x y => A x y
  have member : Am ∈ frameZero F pal := mem_frameZero_of_genPal hg fun x y => (hA x y).symm
  have half := uniformHalf_mem_frameZero F pal Am member r strict fun x y => by
    change F.complexEmbedding (A x y) = _
    rw [hA x y, read x y, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  obtain ⟨m, grp, frame, surj, hframe⟩ :=
    exists_frame_of_half (cspPresentation F atoms) nh F pal cube
      (csp_atom_access F cube atoms mirror) hS
      hpal half
  exact ⟨m, grp, frame, surj, hframe, tied_frame F cube grp atoms he hS mirror frame hframe nh⟩

end SymPlGH.Paper.Standalone.CSPHard
