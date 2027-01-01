module

public import SymPlGH.Evaluation.Odd.Record.TwistRealise
public import SymPlGH.Even.Direct.Even.EvenRouteFullFiniteType

/-!
# The finite type of the twisted record

Lemmas 14.24 and 14.35 and Section 14, Theorem 13.16, Lemmas 13.27 and 13.28 and Theorem 15.22,
read in the labelled frame of Section 14. The twisted resolutions
`(1 ⊗ A_t)^* Π_g (1 ⊗ A_t)` are diagrams of the datum's generators and the twists (`TwistRealise.lean`). On the whole
frame the twist `t` is read by the copy reorder `Â_t`, the exchange of the copy permutation of the slots with the copies
relabelled; since the copies have the points of the class code, `Â_t` is that exchange read into a sort sequence with
the same physical codes, and it is a bank member at the frame chart when the copies are placed alike. So the full
alphabet with the twists has finite type, and the probe columns of the twisted lifted terms lie in a finite bank.

* `tupCast`, `copyMovedSort`, `copyReorder_eq_exchange`: the copy reorder `Â_u` is the exchange `ρ(π)` of the copy
  permutation `π` of the slots, read from the sector of `sort` to the sector of `sort ∘ π⁻¹`, on tuples identified
  pointwise.
* `frameMem_recastOut`, `copyReorder_frameMem`: for copies placed alike (a local code placed as its physical code), a
  frame member recast to a sort sequence with the same physical codes is a member; so the copy reorders are members.
* `EvenDatumCore.twFullRead`, `twFullRead_gen`, `twFullRead_twoSided`, `twFullRead_rooted`: the full reading of the
  datum's generators and of twists read on the whole frame by maps commuting with the regular projection.
* `EvenDatumCore.twBankLetters`, `twBankLetters_mem`, `twFullAlphabet_rays_finite`: the letters of the full alphabet on
  the palette carry the twists, and the full alphabet with the twists has finite type.
* `EvenDatumCore.exists_twistedProbeColumnBank`: the probe columns of the lifted probe maps over the family of the
  datum's generators and the twists lie in a finite bank.
* `exists_routeTwistedProbeColumnBank`, `exists_typedTwistedProbeColumnBank`: the probe columns of the lifted terms of
  the route with twisted resolutions lie in a finite bank, over any datum of the typed names, and over the typed datum
  with the twisted resolutions of the copy reorders.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

/-! ## The copy reorders as bank members -/

section CopyReorderBank

variable {R : Type} [Fintype R] [DecidableEq R] (F₀ : CodeFamily EntranceCode)

/-- **The tuples of two sort sequences with the same physical codes, identified**: a local code has the points of its
physical code. -/
def tupCast {N : ℕ} {w v : Fin N → LocalCode R} (h : ∀ i, LocalCode.forget (w i) = LocalCode.forget (v i)) :
    (localFamily (R := R) F₀).Tup w ≃ (localFamily (R := R) F₀).Tup v :=
  Equiv.cast (congrArg (fun a : Fin N → EntranceCode => ∀ i, F₀.X (a i)) (funext h))

/-- Casting a tuple is heterogeneously the tuple at each position. -/
theorem tupCast_heq {N : ℕ} {w v : Fin N → LocalCode R}
    (h : ∀ i, LocalCode.forget (w i) = LocalCode.forget (v i)) (x : (localFamily (R := R) F₀).Tup w) (i : Fin N) :
    HEq (tupCast F₀ h x i) (x i) := by
  have key : ∀ (a b : Fin N → EntranceCode) (e : a = b) (y : ∀ i, F₀.X (a i)),
      HEq ((Equiv.cast (congrArg (fun a : Fin N → EntranceCode => ∀ i, F₀.X (a i)) e) y) i) (y i) := by
    rintro a b rfl y
    rfl
  exact key _ _ (funext h) x

/-- The relabelling of a point of a local code is the same point. -/
theorem relabelPointEquiv_heq (u : Equiv.Perm R) :
    ∀ (c : LocalCode R) (p : (localFamily (R := R) F₀).X c), HEq (relabelPointEquiv F₀ u c p) p
  | .inl _, _ => HEq.rfl
  | .inr _, _ => HEq.rfl

variable {n : ℕ} (sort : Fin (n + 2) → LocalCode R)
  (hcount : ∀ (u : Equiv.Perm R) (c : LocalCode R), slotCount sort (LocalCode.relabel u c) = slotCount sort c)

/-- **The sort sequence moved by the copy permutation**: the slot `i` carries the sort of the slot `π⁻¹ i`. -/
def copyMovedSort (u : Equiv.Perm R) : Fin (n + 2) → LocalCode R :=
  fun i => sort ((copySlotPerm sort hcount u)⁻¹ i)

/-- The slot `i` has the sort of the slot `π⁻¹ i` relabelled by `u`. -/
theorem sort_eq_relabel_copyMovedSort (u : Equiv.Perm R) (i : Fin (n + 2)) :
    sort i = LocalCode.relabel u (copyMovedSort sort hcount u i) := by
  have h := sort_copySlotPerm sort hcount u ((copySlotPerm sort hcount u)⁻¹ i)
  rwa [show copySlotPerm sort hcount u ((copySlotPerm sort hcount u)⁻¹ i) = i from
    (copySlotPerm sort hcount u).apply_symm_apply i] at h

/-- **The copy permutation keeps the physical codes of the slots.** -/
theorem forget_copyMovedSort (u : Equiv.Perm R) (i : Fin (n + 2)) :
    LocalCode.forget (sort i) = LocalCode.forget (copyMovedSort sort hcount u i) := by
  rw [sort_eq_relabel_copyMovedSort sort hcount u i, LocalCode.forget_relabel]

/-- **The copy reorder is the exchange of the copy permutation into the moved sort sequence** (Section 14): on the
tuples of `sort`, `Â_u` is the exchange `ρ(π)` of the copy permutation `π` of the slots, read from the sector of
`sort` to the sector of `sort ∘ π⁻¹`, whose tuples are those of `sort` (the copies have the points of the class code,
so relabelling a copy fixes its points). -/
theorem copyReorder_eq_exchange (u : Equiv.Perm R) :
    copyReorder F₀ sort hcount u =
      (((localFamily (R := R) F₀).sectorMat (copyMovedSort sort hcount u))ᴴ *
        (localFamily (R := R) F₀).fρ n (copySlotPerm sort hcount u) *
        (localFamily (R := R) F₀).sectorMat sort).submatrix (tupCast F₀ (forget_copyMovedSort sort hcount u)) id := by
  ext x y
  rw [Matrix.submatrix_apply, sector_conj_apply, copyReorder, sector_conj_apply, copyMove, cableRelabel_mul_apply]
  have hpt : (fun i => (relabelPt F₀ u).symm ((localFamily (R := R) F₀).sectorEmb sort x i)) =
      (localFamily (R := R) F₀).sectorEmb (copyMovedSort sort hcount u)
        (tupCast F₀ (forget_copyMovedSort sort hcount u) x) := by
    funext i
    rw [Equiv.symm_apply_eq]
    refine Sigma.ext ?_ ?_
    · exact sort_eq_relabel_copyMovedSort sort hcount u i
    · show HEq (x i) (relabelPointEquiv F₀ u (copyMovedSort sort hcount u i)
        (tupCast F₀ (forget_copyMovedSort sort hcount u) x i))
      exact (tupCast_heq F₀ (forget_copyMovedSort sort hcount u) x i).symm.trans
        (relabelPointEquiv_heq F₀ u (copyMovedSort sort hcount u i)
          (tupCast F₀ (forget_copyMovedSort sort hcount u) x i)).symm
  rw [hpt]
  rfl

variable {q : ℕ} {P : Presentation q q} {Q : ResiduePalette P}

/-- **A frame member recast to a sort sequence with the same physical codes is a member**, for copies placed alike (a
local code placed as its physical code): the words and charts of the two frames are those of the same physical codes,
and their tuples are identified by `tupCast`. -/
theorem frameMem_recastOut (codePl₀ : ∀ s : EntranceCode, PortPlacement Q (F₀.X s)) {N : ℕ}
    (w v v' : Fin (N + 1) → LocalCode R) (h : ∀ i, LocalCode.forget (v' i) = LocalCode.forget (v i))
    (T : Matrix ((localFamily (R := R) F₀).Tup v) ((localFamily (R := R) F₀).Tup w) ℂ)
    (hT : FrameMem (localFamily (R := R) F₀) (fun c => (codePl₀ (LocalCode.forget c)).word)
      (fun c => (codePl₀ (LocalCode.forget c)).wordChart) w v T) :
    FrameMem (localFamily (R := R) F₀) (fun c => (codePl₀ (LocalCode.forget c)).word)
      (fun c => (codePl₀ (LocalCode.forget c)).wordChart) w v' (T.submatrix (tupCast F₀ h) id) := by
  have key : ∀ (a b : Fin (N + 1) → EntranceCode) (e : a = b)
      (T : Matrix (∀ i, F₀.X (b i)) ((localFamily (R := R) F₀).Tup w) ℂ),
      T ∈ Q.currentCodeMapBank (shores (frameCableWord fun i => (codePl₀ (LocalCode.forget (w i))).word))
        (shores (frameCableWord fun i => (codePl₀ (b i)).word))
        (currents (frameCableWord fun i => (codePl₀ (LocalCode.forget (w i))).word))
        (currents (frameCableWord fun i => (codePl₀ (b i)).word))
        (frameCableChart (fun i => (codePl₀ (LocalCode.forget (w i))).word)
          (fun i => (codePl₀ (LocalCode.forget (w i))).wordChart))
        (frameCableChart (fun i => (codePl₀ (b i)).word) (fun i => (codePl₀ (b i)).wordChart)) →
      T.submatrix (Equiv.cast (congrArg (fun a : Fin (N + 1) → EntranceCode => ∀ i, F₀.X (a i)) e)) id ∈
        Q.currentCodeMapBank (shores (frameCableWord fun i => (codePl₀ (LocalCode.forget (w i))).word))
        (shores (frameCableWord fun i => (codePl₀ (a i)).word))
        (currents (frameCableWord fun i => (codePl₀ (LocalCode.forget (w i))).word))
        (currents (frameCableWord fun i => (codePl₀ (a i)).word))
        (frameCableChart (fun i => (codePl₀ (LocalCode.forget (w i))).word)
          (fun i => (codePl₀ (LocalCode.forget (w i))).wordChart))
        (frameCableChart (fun i => (codePl₀ (a i)).word) (fun i => (codePl₀ (a i)).wordChart)) := by
    rintro a b rfl T hT
    have hc : T.submatrix (Equiv.cast (congrArg (fun a : Fin (N + 1) → EntranceCode => ∀ i, F₀.X (a i))
        (rfl : a = a))) id = T := by
      ext x y
      rfl
    rwa [hc]
  exact key (fun i => LocalCode.forget (v' i)) (fun i => LocalCode.forget (v i)) (funext h) T hT

/-- **The copy reorders are bank members at the frame chart** (Theorem 13.16 and Lemma 13.27 and Section 14), for copies
placed
alike: `Â_u` is the exchange of the copy permutation of the slots (`frameExchange_mem`) read on the tuples of `sort`
(`copyReorder_eq_exchange`, `frameMem_recastOut`). -/
theorem copyReorder_frameMem (codePl₀ : ∀ s : EntranceCode, PortPlacement Q (F₀.X s))
    (codeCross : ∀ s t : EntranceCode, F₀.cross s t ∈ Q.currentCodeMapBank
      (Fin.append (shores (codePl₀ s).word) (shores (codePl₀ t).word))
      (Fin.append (shores (codePl₀ t).word) (shores (codePl₀ s).word))
      (Fin.append (currents (codePl₀ s).word) (currents (codePl₀ t).word))
      (Fin.append (currents (codePl₀ t).word) (currents (codePl₀ s).word))
      (orderedProductChart (codePl₀ s).wordChart (codePl₀ t).wordChart)
      (orderedProductChart (codePl₀ t).wordChart (codePl₀ s).wordChart))
    (u : Equiv.Perm R) :
    FrameMem (localFamily (R := R) F₀) (fun c => (codePl₀ (LocalCode.forget c)).word)
      (fun c => (codePl₀ (LocalCode.forget c)).wordChart) sort sort (copyReorder F₀ sort hcount u) := by
  rw [copyReorder_eq_exchange F₀ sort hcount u]
  exact frameMem_recastOut F₀ codePl₀ sort (copyMovedSort sort hcount u) sort
    (forget_copyMovedSort sort hcount u) _
    (frameExchange_mem (Fm := localFamily (R := R) F₀) (fun c => (codePl₀ (LocalCode.forget c)).wordChart_iso)
      (fun c => (codePl₀ (LocalCode.forget c)).wordChart_wire)
      (fun s t => codeCross (LocalCode.forget s) (LocalCode.forget t)) (copySlotPerm sort hcount u) sort
      (copyMovedSort sort hcount u) rfl)

end CopyReorderBank

/-! ## The full alphabet with the twists -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)
  {Tw : Type} (Â : Tw → Matrix (C.family.Tup C.sort) (C.family.Tup C.sort) ℂ)

/-- **The full reading of the datum's generators and the twists** (Theorem 13.16 and Lemmas 13.27, 13.28 and 14.24): the
full reading of
the datum's generators (`fullRead`), and the twist `t` read on the whole frame by `Â_t`, on the numbered tuples. -/
def twFullRead : ∀ {X Y : (C.datum f conj).TWord}, (C.datum f conj).TwGen Tw X Y → Word.Mat (C.fullDim f conj) X Y
  | _, _, .datum g => C.fullRead f conj g
  | _, _, .twist t => (Â t).submatrix C.tupEquiv.symm C.tupEquiv.symm

/-- The alphabet of the full readings of the datum's generators and the twists. -/
abbrev twFullAlphabet : SymPlGH.Decision.Spaces.Alphabet (Option (Fin (C.datum f conj).tensorsR.letters)) :=
  readAlphabet ((C.datum f conj).TwGen Tw) (C.fullDim f conj) (C.twFullRead f conj Â)

variable {f conj}

omit [Field K'] in
/-- A relabelled isometry times its adjoint is the relabelled projection. -/
theorem submatrix_mul_conjTranspose_submatrix {A A' K : Type} [Fintype K] (κ : Matrix A K ℂ) (r : A' → A) :
    κ.submatrix r id * (κ.submatrix r id)ᴴ = (κ * κᴴ).submatrix r r := by
  ext i j
  simp [Matrix.mul_apply]

/-- The projection onto the regular range at the reference letter, on the numbered tuples. -/
theorem projW_reference :
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) (.letter none) =
      (C.resolution.ι * C.resolution.ιᴴ).submatrix C.tupEquiv.symm C.tupEquiv.symm := by
  rw [projW_eq, wC_ref]
  exact submatrix_mul_conjTranspose_submatrix _ _

/-- The projections onto the compressed words are idempotent. -/
theorem projW_mul_self (W : (C.datum f conj).TWord) :
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) W *
        projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) W =
      projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) W := by
  unfold projW
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (wordCompression _ _ _ W)ᴴ,
    wordCompression_iso (C.fullKappa_iso f conj) W, Matrix.one_mul]

variable {Â}

/-- **A twist commuting with the regular projection commutes with the projection of the reference letter.** -/
theorem twist_projW_commute
    (hÂ : ∀ t, Â t * (C.resolution.ι * C.resolution.ιᴴ) = C.resolution.ι * C.resolution.ιᴴ * Â t) (t : Tw) :
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) (.letter none) *
        C.twFullRead f conj Â (.twist t) =
      C.twFullRead f conj Â (.twist t) *
        projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) (.letter none) := by
  rw [projW_reference]
  exact commute_reindex _ _ _ _ _ (hÂ t).symm

/-- **The datum's generators and the twists are the compressions of their full readings** (Lemmas 13.28 and 14.24), for
the twists `A_t = ιᴴ Â_t ι` of the regular range. -/
theorem twFullRead_gen (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {tw : Tw → Matrix (Fin C.rank) (Fin C.rank) ℂ} (htw : ∀ t, tw t = C.resolution.ιᴴ * Â t * C.resolution.ι) :
    ∀ {X Y : (C.datum f conj).TWord} (g : (C.datum f conj).TwGen Tw X Y),
      ((C.datum f conj).twFamily tw).read g = (C.wC f conj Y)ᴴ * C.twFullRead f conj Â g * C.wC f conj X
  | _, _, .datum g => C.fullRead_gen hf g
  | _, _, .twist t => by
    show tw t = (C.wC f conj (.letter none))ᴴ * C.twFullRead f conj Â (.twist t) * C.wC f conj (.letter none)
    rw [htw t, wC_ref]
    exact (compress_reindex _ _ _ _ _).symm

/-- **The full generators and the twists are two-sided** where the datum's generators are those of Theorem 13.16 and
Lemma 13.27: the regular projection is central in the frame, and the twists commute with it. -/
theorem twFullRead_twoSided
    (hÂ : ∀ t, Â t * (C.resolution.ι * C.resolution.ιᴴ) = C.resolution.ι * C.resolution.ιᴴ * Â t)
    {tw : Tw → Matrix (Fin C.rank) (Fin C.rank) ℂ} :
    ∀ {X Y : (C.datum f conj).TWord} (g : (C.datum f conj).TwGen Tw X Y), ((C.datum f conj).twFamily tw).two g →
      projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) Y * C.twFullRead f conj Â g =
        C.twFullRead f conj Â g * projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) X
  | _, _, .datum g, h => C.fullRead_twoSided g h
  | _, _, .twist t, _ => C.twist_projW_commute hÂ t

/-- **Every full generator and every twist is rooted.** -/
theorem twFullRead_rooted
    (hÂ : ∀ t, Â t * (C.resolution.ι * C.resolution.ιᴴ) = C.resolution.ι * C.resolution.ιᴴ * Â t) :
    ∀ {X Y : (C.datum f conj).TWord} (g : (C.datum f conj).TwGen Tw X Y),
      projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) Y * C.twFullRead f conj Â g *
          projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) X =
        projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) Y * C.twFullRead f conj Â g
  | _, _, .datum g => C.fullRead_rooted g
  | _, _, .twist t => by
    rw [C.twist_projW_commute hÂ t, Matrix.mul_assoc, C.projW_mul_self]

variable {q : ℕ} {P : Presentation q q} {Q : ResiduePalette P}

variable (f conj Â) in
/-- **The letters of the full alphabet with the twists placed on the palette**: those of the full alphabet
(`fullBankLetters`), the reference letter on the frame word at the frame chart; a twist is a map of the reference
letter. -/
def twBankLetters (codePl : ∀ s, PortPlacement Q (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement Q (Fin (dimOf names[i]))) :
    BankLetters (C.twFullAlphabet f conj Â) Q where
  word := (C.fullBankLetters f conj codePl pl).word
  chart := (C.fullBankLetters f conj codePl pl).chart
  typed := (C.fullBankLetters f conj codePl pl).typed
  iso := (C.fullBankLetters f conj codePl pl).iso
  wire := (C.fullBankLetters f conj codePl pl).wire

/-- The twisted bank letters realise words as the bank letters do. -/
theorem twBankLetters_realize (codePl : ∀ s, PortPlacement Q (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement Q (Fin (dimOf names[i]))) :
    ∀ X : (C.datum f conj).TWord, (C.twBankLetters f conj Â codePl pl).realization.realize X =
      (C.fullBankLetters f conj codePl pl).realization.realize X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    change SymPlGH.Decision.Spaces.Word.tensor _ _ = SymPlGH.Decision.Spaces.Word.tensor _ _
    rw [twBankLetters_realize codePl pl X, twBankLetters_realize codePl pl Y]

/-- The tuple charts of the twisted bank letters agree with those of the bank letters. -/
theorem twBankLetters_tupleChart (codePl : ∀ s, PortPlacement Q (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement Q (Fin (dimOf names[i]))) :
    ∀ X : (C.datum f conj).TWord,
      HEq ((C.twBankLetters f conj Â codePl pl).tupleChart X) ((C.fullBankLetters f conj codePl pl).tupleChart X)
  | .empty => HEq.rfl
  | .letter _ => HEq.rfl
  | .tensor X Y => orderedProductChart_heq (congrArg len (C.twBankLetters_realize codePl pl X))
      (congrArg len (C.twBankLetters_realize codePl pl Y)) (twBankLetters_tupleChart codePl pl X)
      (twBankLetters_tupleChart codePl pl Y)

/-- **The full generators and the twists are zero or bank members** (Theorem 13.16 and Lemmas 13.27 and 14.35): the
datum's generators
by `fullBankLetters_mem`, the twists when they are members at the frame chart. -/
theorem twBankLetters_mem (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement Q (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement Q (Fin (dimOf names[i])))
    (hd : ∀ i : Fin names.length, 0 < dimOf names[i])
    (codeMul : ∀ s, copyProduct (C.family.X s) ∈ Q.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl s).word)) (shores (codePl s).word)
      (Fin.append (currents (codePl s).word) (currents (codePl s).word)) (currents (codePl s).word)
      (orderedProductChart (codePl s).wordChart (codePl s).wordChart) (codePl s).wordChart)
    (codeCross : ∀ s t, C.family.cross s t ∈ Q.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl t).word))
      (Fin.append (shores (codePl t).word) (shores (codePl s).word))
      (Fin.append (currents (codePl s).word) (currents (codePl t).word))
      (Fin.append (currents (codePl t).word) (currents (codePl s).word))
      (orderedProductChart (codePl s).wordChart (codePl t).wordChart)
      (orderedProductChart (codePl t).wordChart (codePl s).wordChart))
    (codeUnit : ∀ s, unitColumn (C.family.X s) ∈ Q.currentCodeMapBank
      (shores (.empty : Decision.Spaces.Word (Typed.Letter Q))) (shores (codePl s).word)
      (currents (.empty : Decision.Spaces.Word (Typed.Letter Q))) (currents (codePl s).word)
      (emptyChart q) (codePl s).wordChart)
    (codePass : ∀ a s, (C.letterCarrier a).pass s ∈ Q.currentCodeMapBank
      (Fin.append (codePl s).shore (C.letterPlacement pl a).shore)
      (Fin.append (C.letterPlacement pl a).shore (codePl s).shore)
      (Fin.append (codePl s).current (C.letterPlacement pl a).current)
      (Fin.append (C.letterPlacement pl a).current (codePl s).current)
      (orderedProductChart (codePl s).chart (C.letterPlacement pl a).chart)
      (orderedProductChart (C.letterPlacement pl a).chart (codePl s).chart))
    (memCoaction : ∀ a : Fin (2 * names.length),
      SymPlGH.Evaluation.Frames.coactionMatrix (C.letterReader a).proj ∈ Q.currentCodeMapBank
        (shores (C.letterPlacement pl a).word)
        (Fin.append (shores (codePl (C.letterSort (nameOf a) (orientOf a))).word)
          (shores (C.letterPlacement pl a).word))
        (currents (C.letterPlacement pl a).word)
        (Fin.append (currents (codePl (C.letterSort (nameOf a) (orientOf a))).word)
          (currents (C.letterPlacement pl a).word))
        (C.letterPlacement pl a).wordChart
        (orderedProductChart (codePl (C.letterSort (nameOf a) (orientOf a))).wordChart
          (C.letterPlacement pl a).wordChart))
    (memCoupon : ∀ k : Fin C.coupons,
      (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) ∈ Q.currentCodeMapBank
        (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
        (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
        (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
        (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
        ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponIn k)) *
          C.wC f conj (listWord ((C.datum f conj).couponIn k)))
        ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponOut k)) *
          C.wC f conj (listWord ((C.datum f conj).couponOut k))))
    (memÂ : ∀ t, Â t ∈ Q.currentCodeMapBank (shores (C.frameWord codePl)) (shores (C.frameWord codePl))
      (currents (C.frameWord codePl)) (currents (C.frameWord codePl)) (C.frameChart codePl) (C.frameChart codePl)) :
    ∀ {X Y : (C.datum f conj).TWord} (g : (C.twFullAlphabet f conj Â).Gen X Y),
      (C.twFullAlphabet f conj Â).read g = 0 ∨ (C.twFullAlphabet f conj Â).read g ∈ Q.currentCodeMapBank
        (shores ((C.twBankLetters f conj Â codePl pl).realization.realize X))
        (shores ((C.twBankLetters f conj Â codePl pl).realization.realize Y))
        (currents ((C.twBankLetters f conj Â codePl pl).realization.realize X))
        (currents ((C.twBankLetters f conj Â codePl pl).realization.realize Y))
        ((C.twBankLetters f conj Â codePl pl).tupleChart X) ((C.twBankLetters f conj Â codePl pl).tupleChart Y)
  | X, Y, .datum g => by
    rcases C.fullBankLetters_mem hf codePl pl hd codeMul codeCross codeUnit codePass
        (fun a i => C.litReader_mem codePl pl codeMul codeCross codeUnit a (memCoaction a) i) memCoupon g with h | h
    · exact Or.inl h
    · exact Or.inr (bank_congr_words (C.twBankLetters_realize codePl pl X).symm
        (C.twBankLetters_realize codePl pl Y).symm (C.twBankLetters_tupleChart codePl pl X).symm
        (C.twBankLetters_tupleChart codePl pl Y).symm h)
  | _, _, .twist t => Or.inr (Q.currentCodeMapBank_recastCuts (memÂ t) rfl rfl rfl rfl rfl rfl
      C.tupEquiv.symm C.tupEquiv.symm rfl rfl)

/-- **The full alphabet with the twists has finite type** (Lemmas 13.28 and 14.35 and Theorem 15.22): on a palette whose
typed
actual class has finitely many rays between any two typed words, when the twists are members at the frame chart. -/
theorem twFullAlphabet_rays_finite (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (typedFT : ∀ X Y : Decision.Spaces.Word (Typed.Letter Q), (actualRays P.field.complexEmbedding X Y).Finite)
    (codePl : ∀ s, PortPlacement Q (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement Q (Fin (dimOf names[i])))
    (hd : ∀ i : Fin names.length, 0 < dimOf names[i])
    (codeMul : ∀ s, copyProduct (C.family.X s) ∈ Q.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl s).word)) (shores (codePl s).word)
      (Fin.append (currents (codePl s).word) (currents (codePl s).word)) (currents (codePl s).word)
      (orderedProductChart (codePl s).wordChart (codePl s).wordChart) (codePl s).wordChart)
    (codeCross : ∀ s t, C.family.cross s t ∈ Q.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl t).word))
      (Fin.append (shores (codePl t).word) (shores (codePl s).word))
      (Fin.append (currents (codePl s).word) (currents (codePl t).word))
      (Fin.append (currents (codePl t).word) (currents (codePl s).word))
      (orderedProductChart (codePl s).wordChart (codePl t).wordChart)
      (orderedProductChart (codePl t).wordChart (codePl s).wordChart))
    (codeUnit : ∀ s, unitColumn (C.family.X s) ∈ Q.currentCodeMapBank
      (shores (.empty : Decision.Spaces.Word (Typed.Letter Q))) (shores (codePl s).word)
      (currents (.empty : Decision.Spaces.Word (Typed.Letter Q))) (currents (codePl s).word)
      (emptyChart q) (codePl s).wordChart)
    (codePass : ∀ a s, (C.letterCarrier a).pass s ∈ Q.currentCodeMapBank
      (Fin.append (codePl s).shore (C.letterPlacement pl a).shore)
      (Fin.append (C.letterPlacement pl a).shore (codePl s).shore)
      (Fin.append (codePl s).current (C.letterPlacement pl a).current)
      (Fin.append (C.letterPlacement pl a).current (codePl s).current)
      (orderedProductChart (codePl s).chart (C.letterPlacement pl a).chart)
      (orderedProductChart (C.letterPlacement pl a).chart (codePl s).chart))
    (memCoaction : ∀ a : Fin (2 * names.length),
      SymPlGH.Evaluation.Frames.coactionMatrix (C.letterReader a).proj ∈ Q.currentCodeMapBank
        (shores (C.letterPlacement pl a).word)
        (Fin.append (shores (codePl (C.letterSort (nameOf a) (orientOf a))).word)
          (shores (C.letterPlacement pl a).word))
        (currents (C.letterPlacement pl a).word)
        (Fin.append (currents (codePl (C.letterSort (nameOf a) (orientOf a))).word)
          (currents (C.letterPlacement pl a).word))
        (C.letterPlacement pl a).wordChart
        (orderedProductChart (codePl (C.letterSort (nameOf a) (orientOf a))).wordChart
          (C.letterPlacement pl a).wordChart))
    (memCoupon : ∀ k : Fin C.coupons,
      (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) ∈ Q.currentCodeMapBank
        (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
        (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
        (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
        (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
        ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponIn k)) *
          C.wC f conj (listWord ((C.datum f conj).couponIn k)))
        ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponOut k)) *
          C.wC f conj (listWord ((C.datum f conj).couponOut k))))
    (memÂ : ∀ t, Â t ∈ Q.currentCodeMapBank (shores (C.frameWord codePl)) (shores (C.frameWord codePl))
      (currents (C.frameWord codePl)) (currents (C.frameWord codePl)) (C.frameChart codePl) (C.frameChart codePl))
    (X Y : (C.datum f conj).TWord) :
    (projectiveRay ℂ '' Set.range
      ((C.twFullAlphabet f conj Â).read' : Diagram ((C.datum f conj).TwGen Tw) X Y → _)).Finite :=
  (C.twBankLetters f conj Â codePl pl).rays_finite_of_bank_or_zero
    (C.twBankLetters_mem hf codePl pl hd codeMul codeCross codeUnit codePass memCoaction memCoupon memÂ) typedFT X Y

end EvenDatumCore

end SymPlGH.Record.Direct

/-! ## The probe bank of the twisted lifted terms of the route -/

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Opened SymPlGH.Even.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

section Route

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : SymPlGH.Record.Direct.Letter → Equiv.Perm R)
  {q : ℕ} {P : Presentation q q} {Q : ResiduePalette P}

end Route

section TypedDatum

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {names : List ℕ} {dimOf : ℕ → ℕ}
  (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R) (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)
  {q : ℕ} {P : Presentation q q} {Q : ResiduePalette P}

end TypedDatum

end SymPlGH.Record.Direct
