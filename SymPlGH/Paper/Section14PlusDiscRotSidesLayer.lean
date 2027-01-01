module

public import SymPlGH.Paper.Section14PlusDiscRotSidesPieces

/-!
# The images of the letters of the layer of the sides (Section 14.10, Lemma 14.47)

The layer of the sides of the expansion of the map of a rotated form is
`G = (1_{A_R} ⊗ side_L) ; (side_R ⊗ 1_{B_L})`: the identity of the source of the right side beside the left side,
then the right side beside the identity of the target of the left side. A side is the identity of the dual ports `D`
where it is an identity, and the transport past `D` with its current legs bent where it is a map (`sideEO`). With the
images of the port letters and of the segments of the currents of each side, the two letters of every band and leaf
step of `G` have the same image (`PieceImg.layer`), the images read along the source of `G` being the sources of the
sides and the port letters, along its target the port letters and the targets of the sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws

/-! ## A side given by its currents -/

/-- **A side**: the identity of the ports `D` (no current), or the transport past `D` with its current legs bent,
from the wire of the dual current `(N, true)`, the current `M` entering the transport. -/
def sideEO (D : List (ℕ × Bool)) : Option (ℕ × ℕ) → CExpr P.R.signature
  | none => Cat.idPorts ws D
  | some (N, M) => sideTE Cat ws D N M

/-- The port of the source of a side. -/
def srcPortsO : Option (ℕ × ℕ) → List (ℕ × Bool)
  | none => []
  | some (N, _) => [(Cat.leafAddr ws (N, true), false)]

/-- The port of the target of a side. -/
def tgtPortsO : Option (ℕ × ℕ) → List (ℕ × Bool)
  | none => []
  | some (_, M) => [(Cat.leafAddr ws (M, true), false)]

/-- The images read along the source of a side before its ports: the segment `0` of a side that is a map. -/
def srcWO {α : Type} (sI : ℕ → α) : Option (ℕ × ℕ) → List α
  | none => []
  | some _ => [sI 0]

/-- The images read along the target of a side after its ports: the segment `n` of a side that is a map. -/
def tgtWO {α : Type} (sI : ℕ → α) (n : ℕ) : Option (ℕ × ℕ) → List α
  | none => []
  | some _ => [sI n]

/-- The images at a side. -/
def sideImgO {α : Type} (pI : ℕ → ℕ → α) (sI : ℕ → α) (D : List (ℕ × Bool)) (o : ℕ) :
    Option (ℕ × ℕ) → ℕ × ℕ → α
  | none => sideIdImg pI 0 o
  | some _ => sideImgT Cat (ws := ws) pI sI D o

/-- **The words of a side**: single letters at the leaves of its currents, one letter more at its tables. -/
def RotSideWordsOK (D : List (ℕ × Bool)) : Option (ℕ × ℕ) → Prop
  | none => True
  | some (N, M) => (portWordAt (𝑊) (Cat.leafAddr ws (N, true), false)).length = 1 ∧
      (portWordAt (𝑊) (Cat.leafAddr ws (N, false), false)).length = 1 ∧
      (portWordAt (𝑊) (Cat.leafAddr ws (M, false), false)).length = 1 ∧
      (portWordAt (𝑊) (Cat.leafAddr ws (M, true), false)).length = 1 ∧ SideTFOk Cat ws D M

theorem occFree_sideEO (D : List (ℕ × Bool)) : ∀ s : Option (ℕ × ℕ), OccFree (sideEO Cat ws D s) = true
  | none => occFree_idPorts Cat ws D
  | some (N, M) => occFree_sideTE Cat D N M

/-- **The layer of the sides.** -/
def layerE (D : List (ℕ × Bool)) (sR sL : Option (ℕ × ℕ)) : CExpr P.R.signature :=
  .comp (.tensor (Cat.idPorts ws (srcPortsO Cat ws sR)) (sideEO Cat ws D sL))
    (.tensor (sideEO Cat ws D sR) (Cat.idPorts ws (tgtPortsO Cat ws sL)))

theorem occFree_layerE (D : List (ℕ × Bool)) (sR sL : Option (ℕ × ℕ)) : OccFree (layerE Cat ws D sR sL) = true := by
  simp [layerE, OccFree, occFree_idPorts Cat ws, occFree_sideEO]

/-- **The images at the layer of the sides** at the leaf `o`. -/
def layerImg {α : Type} (pI : ℕ → ℕ → α) (sIR sIL : ℕ → α) (D : List (ℕ × Bool)) (sR sL : Option (ℕ × ℕ)) (o : ℕ)
    (x : ℕ × ℕ) : α :=
  if x.1 < o + leafCount (Cat.idPorts ws (srcPortsO Cat ws sR)) then sIR 0
  else if x.1 < o + leafCount (CExpr.tensor (Cat.idPorts ws (srcPortsO Cat ws sR)) (sideEO Cat ws D sL)) then
    sideImgO Cat ws pI sIL D (o + leafCount (Cat.idPorts ws (srcPortsO Cat ws sR))) sL x
  else if x.1 < o + leafCount (CExpr.tensor (Cat.idPorts ws (srcPortsO Cat ws sR)) (sideEO Cat ws D sL)) +
      leafCount (sideEO Cat ws D sR) then
    sideImgO Cat ws pI sIR D (o + leafCount (CExpr.tensor (Cat.idPorts ws (srcPortsO Cat ws sR)) (sideEO Cat ws D sL)))
      sR x
  else sIL D.length

variable {ws} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {cT : CExpr P.R.signature}
  {img : ℕ × ℕ → ℕ × ℕ} {pI : ℕ → ℕ → ℕ × ℕ}

/-- **A side.** -/
theorem PieceImg.sideO (hpass : ∀ l s t' j, passes l s t' j → 0 < j ∧ tableCont (𝑊) s (portWordAt (𝑊) s).length j = j - 1)
    {D : List (ℕ × Bool)} (hD : D ≠ []) {sI : ℕ → ℕ × ℕ} :
    ∀ (s : Option (ℕ × ℕ)) (o : ℕ) {i vb : ℕ}, PosAt cT (sideEO Cat ws D s) o i vb → RotSideWordsOK Cat ws D s →
    (∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount (sideEO Cat ws D s) → img x = sideImgO Cat ws pI sI D o s x) →
    PieceImg (𝑊) passes cT img (sideEO Cat ws D s) o (srcWO sI s ++ sidePortW Cat ws pI 0 D)
      (sidePortW Cat ws pI 0 D ++ tgtWO sI D.length s)
  | none, o, _, _, hp, _, h => by
      exact (PieceImg.idPorts Cat (passes := passes) D 0 o hp h).congr (by simp [srcWO]) (by simp [tgtWO])
  | some (N, M), o, _, _, hp, hok, h => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hok
      exact PieceImg.sideT Cat hpass hD N M o hp h1 h2 h3 h4 h5 h

/-- **The identities of a port of a single letter** with one image. -/
theorem PieceImg.idPortsOne {ps : List (ℕ × Bool)} {o i vb : ℕ} {v : ℕ × ℕ}
    (hp : PosAt cT (Cat.idPorts ws ps) o i vb) (hl : ∀ q ∈ ps, (portWordAt (𝑊) q).length = 1)
    (hps : ps.length ≤ 1)
    (h : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount (Cat.idPorts ws ps) → img x = v) :
    PieceImg (𝑊) passes cT img (Cat.idPorts ws ps) o (ps.map fun _ => v) (ps.map fun _ => v) := by
  have hi := PieceImg.idPorts Cat (passes := passes) (img := img) (pI := fun _ _ => v) ps 0 o hp
    (fun x h1 h2 => by rw [h x h1 h2]; rfl)
  match ps, hl, hps with
  | [], _, _ => simpa [sidePortW] using hi
  | [q], hl, _ => simpa [sidePortW, hl q (by simp)] using hi

theorem srcPortsO_one (s : Option (ℕ × ℕ)) (hs : ∀ N M, s = some (N, M) →
    (portWordAt (𝑊) (Cat.leafAddr ws (N, true), false)).length = 1) :
    ∀ q ∈ srcPortsO Cat ws s, (portWordAt (𝑊) q).length = 1 := by
  cases s with
  | none => simp [srcPortsO]
  | some nm => obtain ⟨N, M⟩ := nm; simpa [srcPortsO] using hs N M rfl

theorem tgtPortsO_one (s : Option (ℕ × ℕ)) (hs : ∀ N M, s = some (N, M) →
    (portWordAt (𝑊) (Cat.leafAddr ws (M, true), false)).length = 1) :
    ∀ q ∈ tgtPortsO Cat ws s, (portWordAt (𝑊) q).length = 1 := by
  cases s with
  | none => simp [tgtPortsO]
  | some nm => obtain ⟨N, M⟩ := nm; simpa [tgtPortsO] using hs N M rfl

theorem srcPortsO_map (s : Option (ℕ × ℕ)) (v : ℕ × ℕ) (sI : ℕ → ℕ × ℕ) (hv : v = sI 0) :
    (srcPortsO Cat ws s).map (fun _ => v) = srcWO sI s := by
  cases s <;> simp [srcPortsO, srcWO, hv]

theorem tgtPortsO_map (s : Option (ℕ × ℕ)) (v : ℕ × ℕ) (sI : ℕ → ℕ × ℕ) (n : ℕ) (hv : v = sI n) :
    (tgtPortsO Cat ws s).map (fun _ => v) = tgtWO sI n s := by
  cases s <;> simp [tgtPortsO, tgtWO, hv]

theorem sideOK_src {D : List (ℕ × Bool)} {s : Option (ℕ × ℕ)} (h : RotSideWordsOK Cat ws D s) :
    ∀ N M, s = some (N, M) → (portWordAt (𝑊) (Cat.leafAddr ws (N, true), false)).length = 1 := by
  rintro N M rfl; exact h.1

theorem sideOK_tgt {D : List (ℕ × Bool)} {s : Option (ℕ × ℕ)} (h : RotSideWordsOK Cat ws D s) :
    ∀ N M, s = some (N, M) → (portWordAt (𝑊) (Cat.leafAddr ws (M, true), false)).length = 1 := by
  rintro N M rfl; exact h.2.2.2.1

/-- Evaluation of `layerImg` at a letter in a known part. -/
local macro "layer_eval" : tactic =>
  `(tactic| (simp only [layerImg]; split_ifs <;> first | rfl | (exfalso; (try simp only [lc_tensor, lc_comp] at *); omega)))

/-- **The layer of the sides**: from the sources of the sides and the port letters to the port letters and the
targets of the sides. -/
theorem PieceImg.layer (hpass : ∀ l s t' j, passes l s t' j → 0 < j ∧ tableCont (𝑊) s (portWordAt (𝑊) s).length j = j - 1)
    {D : List (ℕ × Bool)} (hD : D ≠ []) {sIR sIL : ℕ → ℕ × ℕ} (sR sL : Option (ℕ × ℕ)) (o : ℕ) {i vb : ℕ}
    (hp : PosAt cT (layerE Cat ws D sR sL) o i vb) (hR : RotSideWordsOK Cat ws D sR) (hL : RotSideWordsOK Cat ws D sL)
    (h : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount (layerE Cat ws D sR sL) →
      img x = layerImg Cat ws pI sIR sIL D sR sL o x) :
    PieceImg (𝑊) passes cT img (layerE Cat ws D sR sL) o
      (srcWO sIR sR ++ srcWO sIL sL ++ sidePortW Cat ws pI 0 D)
      (sidePortW Cat ws pI 0 D ++ tgtWO sIR D.length sR ++ tgtWO sIL D.length sL) := by
  unfold layerE at hp h ⊢
  have hA := PieceImg.idPortsOne Cat (passes := passes) (img := img) (v := sIR 0) hp.compL.tens_l
    (srcPortsO_one Cat sR (sideOK_src Cat hR)) (by cases sR <;> simp [srcPortsO])
    (fun x h1 h2 => by
      rw [h x h1 (by (try simp only [lc_tensor, lc_comp] at h2 ⊢); omega)]
      layer_eval)
  rw [srcPortsO_map Cat sR _ sIR rfl] at hA
  have hSL := PieceImg.sideO Cat (img := img) (pI := pI) (sI := sIL) hpass hD sL _ hp.compL.tens_r hL
    (fun x h1 h2 => by
      rw [h x (by omega) (by (try simp only [lc_tensor, lc_comp] at h2 ⊢); omega)]
      layer_eval)
  have hSR := PieceImg.sideO Cat (img := img) (pI := pI) (sI := sIR) hpass hD sR _ hp.compR.tens_l hR
    (fun x h1 h2 => by
      rw [h x (by (try simp only [lc_tensor, lc_comp] at h1 ⊢); omega) (by (try simp only [lc_tensor, lc_comp] at h2 ⊢); omega)]
      layer_eval)
  have hB := PieceImg.idPortsOne Cat (passes := passes) (img := img) (v := sIL D.length) hp.compR.tens_r
    (tgtPortsO_one Cat sL (sideOK_tgt Cat hL)) (by cases sL <;> simp [tgtPortsO])
    (fun x h1 h2 => by
      try simp only [lc_tensor, lc_comp] at h1 h2
      rw [h x (by (try simp only [lc_tensor, lc_comp]); omega) (by (try simp only [lc_tensor, lc_comp]); omega)]
      layer_eval)
  rw [tgtPortsO_map Cat sL _ sIL D.length rfl] at hB
  have h1 := hA.tensor hSL
  have h2 := hSR.tensor hB
  have hmid : srcWO sIR sR ++ (sidePortW Cat ws pI 0 D ++ tgtWO sIL D.length sL) =
      (srcWO sIR sR ++ sidePortW Cat ws pI 0 D) ++ tgtWO sIL D.length sL := by simp
  rw [hmid] at h1
  exact (h1.comp h2).congr (by simp) (by simp)

end SymPlGH.Paper.Section14Record
