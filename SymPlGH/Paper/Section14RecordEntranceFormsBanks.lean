module

public import SymPlGH.Paper.Section14RecordEntranceFormsValues

/-!
# The bank wires of the contents of the faces of `D₀` (proof of Lemma 14.23, `Boxes`, the count)

The forms of the contents of the faces carry their base vectors on bank wires: the wires of the boxes, the wires
carried across a string by a rotation, and the wires gathered by a juxtaposition. They are read off the contents of
the faces along the steps that write them (`sectorW`, `pairBankW`, `faceW`): every bank wire of a box, of a rotated form
or of a gather map is listed (`entranceBanks`), at most eight for a sector, ten for a pair of sectors besides its two
sectors, and two for each further pair of a face; so at most `14|E|` in all (`length_entranceBanks_le`), and the
program of `D₀` with a leaf for each has at most `18|E|` nodes (`entranceWithForms_programNodes_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData)

/-! ## The bank wires read off the steps -/

/-- **The wires of a form carried across the string of the node `p`** of the program of `D₀`. -/
def rotW (p : ℕ) (R L : Option ℕ) : Option ℕ × Option ℕ :=
  (R.map (ops.rotWire true ((entranceAt C x wt).program.word p)),
    L.map (ops.rotWire false ((entranceAt C x wt).program.word p)))

/-- The wires of two gathered forms. -/
def gatherW (R₁ L₁ R₂ L₂ : Option ℕ) : Option ℕ × Option ℕ :=
  (ops.gatherR R₁ L₁ R₂ L₂, ops.gatherL R₁ L₁ R₂ L₂)

/-- The list of the wires of a form. -/
def wiresOf (w : Option ℕ × Option ℕ) : List ℕ := w.1.toList ++ w.2.toList

/-- **The bank wires of a sector**, and the wires of its form: the wires of its boxes, of the rotated split box and
of the gather map of the last corner. -/
def sectorW (s : Bool) (key m o k : ℕ) : List ℕ × Option ℕ × Option ℕ :=
  if m = 1 then (wiresOf (B.wR key, B.wL key), B.wR key, B.wL key)
  else if k = 0 then ([], none, none)
  else if k + 1 < m then
    (wiresOf (B.sR s m (k + 1), B.sL s m (k + 1)) ++
        wiresOf (rotW C x wt ops (o + m + (k + 1)) (B.sR s m (k + 1)) (B.sL s m (k + 1))),
      rotW C x wt ops (o + m + (k + 1)) (B.sR s m (k + 1)) (B.sL s m (k + 1)))
  else
    (wiresOf (B.sR s m m, B.sL s m m) ++ wiresOf (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m)) ++
        wiresOf (B.wR key, B.wL key) ++
        wiresOf (gatherW ops (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m)).1
          (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m)).2 (B.wR key) (B.wL key)),
      gatherW ops (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m)).1
        (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m)).2 (B.wR key) (B.wL key))

/-- The bank wires of the sector of an unshaded dart. -/
def dartW (d : Fin (board D x).dartCount) : List ℕ × Option ℕ × Option ℕ :=
  sectorW C x wt ops B (shoreSide (dartSite x d)) (wt (dartSite x d)) (halfDegree x (dartSite x d))
    (siteOffset x (dartSite x d)) (sectorIndex x d)

/-- **The bank wires of a pair of sectors**, and the wires of its form: the wires of the box of the edge, of its
rotation, of the right sector, of the first gather map, of its rotation, of the left sector and of the second gather
map. -/
def pairBankW (dR dL : Fin (board D x).dartCount) : List ℕ × Option ℕ × Option ℕ :=
  let e := rotW C x wt ops (dartKeepDual x dR) B.eR B.eL
  let sR := dartW C x wt ops B dR
  let g₁ := gatherW ops e.1 e.2 sR.2.1 sR.2.2
  let r₁ := rotW C x wt ops (dartKeepDual x dL) g₁.1 g₁.2
  let sL := dartW C x wt ops B dL
  let g₂ := gatherW ops r₁.1 r₁.2 sL.2.1 sL.2.2
  (wiresOf (B.eR, B.eL) ++ wiresOf e ++ sR.1 ++ wiresOf g₁ ++ wiresOf r₁ ++ sL.1 ++ wiresOf g₂, g₂)

/-- The bank wires of the further pairs of a face, each gathered with the content so far. -/
def pairsRestW : List (Fin (board D x).dartCount) → Option ℕ × Option ℕ → List ℕ × Option ℕ × Option ℕ
  | dR :: dL :: l, w =>
    ((pairBankW C x wt ops B dR dL).1 ++
        wiresOf (gatherW ops w.1 w.2 (pairBankW C x wt ops B dR dL).2.1 (pairBankW C x wt ops B dR dL).2.2) ++
        (pairsRestW l (gatherW ops w.1 w.2 (pairBankW C x wt ops B dR dL).2.1 (pairBankW C x wt ops B dR dL).2.2)).1,
      (pairsRestW l (gatherW ops w.1 w.2 (pairBankW C x wt ops B dR dL).2.1 (pairBankW C x wt ops B dR dL).2.2)).2)
  | _, w => ([], w)

/-- The bank wires of the content of a face. -/
def faceW (d : Fin (board D x).dartCount) : List ℕ × Option ℕ × Option ℕ :=
  match (faceWalk x d).reverse with
  | dR :: dL :: l =>
    ((pairBankW C x wt ops B dR dL).1 ++ (pairsRestW C x wt ops B l (pairBankW C x wt ops B dR dL).2).1,
      (pairsRestW C x wt ops B l (pairBankW C x wt ops B dR dL).2).2)
  | _ => ([], none, none)

/-- The bank wires of the contents of a list of faces. -/
def facesW : List (Fin (board D x).dartCount) → List ℕ
  | [] => []
  | d :: ds => (faceW C x wt ops B d).1 ++ facesW ds

/-- **The bank wires of the contents of the faces of `D₀`**: one leaf of the program for each. -/
def entranceBanks : List ℕ := facesW C x wt ops B (faceStarts x)

/-- **The wires of the form of a sector are listed for it.** -/
theorem sectorW_sides_mem (s : Bool) (key m o k : ℕ) (b : ℕ) (hb : b ∈ wiresOf (sectorW C x wt ops B s key m o k).2) :
    b ∈ (sectorW C x wt ops B s key m o k).1 := by
  unfold sectorW at hb ⊢
  split_ifs at hb ⊢
  · exact hb
  · simp [wiresOf] at hb
  · exact List.mem_append_right _ hb
  · exact List.mem_append_right _ hb

theorem dartW_sides_mem (d : Fin (board D x).dartCount) (b : ℕ) (hb : b ∈ wiresOf (dartW C x wt ops B d).2) :
    b ∈ (dartW C x wt ops B d).1 := sectorW_sides_mem C x wt ops B _ _ _ _ _ b hb

/-- **The wires of the form of a pair are listed for it.** -/
theorem pairBankW_sides_mem (dR dL : Fin (board D x).dartCount) (b : ℕ)
    (hb : b ∈ wiresOf (pairBankW C x wt ops B dR dL).2) : b ∈ (pairBankW C x wt ops B dR dL).1 :=
  List.mem_append_right _ hb

/-! ## The wires listed for a pair -/

theorem mem_wiresOf {b : ℕ} {w : Option ℕ × Option ℕ} : b ∈ wiresOf w ↔ b ∈ w.1.toList ++ w.2.toList := Iff.rfl

/-- **The wires listed for a pair of sectors**: the box of the edge, its rotation, the right sector, the first gather
map, its rotation, the left sector and the second gather map. -/
theorem mem_pairBankW (dR dL : Fin (board D x).dartCount) (b : ℕ)
    (h : b ∈ wiresOf (B.eR, B.eL) ∨ b ∈ wiresOf (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL) ∨
      b ∈ (dartW C x wt ops B dR).1 ∨
      b ∈ wiresOf (gatherW ops (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL).1
        (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL).2 (dartW C x wt ops B dR).2.1 (dartW C x wt ops B dR).2.2) ∨
      b ∈ wiresOf (rotW C x wt ops (dartKeepDual x dL)
        (gatherW ops (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL).1
          (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL).2 (dartW C x wt ops B dR).2.1 (dartW C x wt ops B dR).2.2).1
        (gatherW ops (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL).1
          (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL).2 (dartW C x wt ops B dR).2.1 (dartW C x wt ops B dR).2.2).2) ∨
      b ∈ (dartW C x wt ops B dL).1 ∨ b ∈ wiresOf (pairBankW C x wt ops B dR dL).2) :
    b ∈ (pairBankW C x wt ops B dR dL).1 := by
  show b ∈ wiresOf (B.eR, B.eL) ++ wiresOf (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL) ++ _ ++ _ ++ _ ++ _ ++ _
  simp only [List.mem_append]
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-! ## The count -/

theorem length_wiresOf_le (w : Option ℕ × Option ℕ) : (wiresOf w).length ≤ 2 := by
  obtain ⟨a, b⟩ := w
  cases a <;> cases b <;> simp [wiresOf]

theorem length_sectorW_le (s : Bool) (key m o k : ℕ) : (sectorW C x wt ops B s key m o k).1.length ≤ 8 := by
  unfold sectorW
  split_ifs
  · exact (length_wiresOf_le _).trans (by omega)
  · simp
  · simp only [List.length_append]
    have := length_wiresOf_le (B.sR s m (k + 1), B.sL s m (k + 1))
    have := length_wiresOf_le (rotW C x wt ops (o + m + (k + 1)) (B.sR s m (k + 1)) (B.sL s m (k + 1)))
    omega
  · simp only [List.length_append]
    have := length_wiresOf_le (B.sR s m m, B.sL s m m)
    have := length_wiresOf_le (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m))
    have := length_wiresOf_le (B.wR key, B.wL key)
    have := length_wiresOf_le (gatherW ops (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m)).1
          (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m)).2 (B.wR key) (B.wL key))
    omega

theorem length_dartW_le (d : Fin (board D x).dartCount) : (dartW C x wt ops B d).1.length ≤ 8 :=
  length_sectorW_le C x wt ops B _ _ _ _ _

theorem length_pairBankW_le (dR dL : Fin (board D x).dartCount) : (pairBankW C x wt ops B dR dL).1.length ≤ 26 := by
  have h1 := length_dartW_le C x wt ops B dR
  have h2 := length_dartW_le C x wt ops B dL
  unfold pairBankW
  simp only [List.length_append]
  have hW := fun w => length_wiresOf_le w
  have := hW (B.eR, B.eL)
  have := hW (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL)
  generalize dartW C x wt ops B dR = SR at h1 ⊢
  generalize dartW C x wt ops B dL = SL at h2 ⊢
  have := hW (gatherW ops (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL).1
    (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL).2 SR.2.1 SR.2.2)
  generalize gatherW ops (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL).1
    (rotW C x wt ops (dartKeepDual x dR) B.eR B.eL).2 SR.2.1 SR.2.2 = G at *
  have := hW (rotW C x wt ops (dartKeepDual x dL) G.1 G.2)
  have := hW (gatherW ops (rotW C x wt ops (dartKeepDual x dL) G.1 G.2).1
    (rotW C x wt ops (dartKeepDual x dL) G.1 G.2).2 SL.2.1 SL.2.2)
  omega

theorem length_pairsRestW_le : ∀ (l : List (Fin (board D x).dartCount)) (w : Option ℕ × Option ℕ),
    (pairsRestW C x wt ops B l w).1.length ≤ 14 * l.length
  | dR :: dL :: l, w => by
    have h1 := length_pairBankW_le C x wt ops B dR dL
    have h2 := length_pairsRestW_le l (gatherW ops w.1 w.2 (pairBankW C x wt ops B dR dL).2.1
      (pairBankW C x wt ops B dR dL).2.2)
    have a1 := length_wiresOf_le (gatherW ops w.1 w.2 (pairBankW C x wt ops B dR dL).2.1
      (pairBankW C x wt ops B dR dL).2.2)
    simp only [pairsRestW, List.length_append, List.length_cons]
    omega
  | [], _ => by simp [pairsRestW]
  | [_], _ => by simp [pairsRestW]

theorem length_faceW_le (d : Fin (board D x).dartCount) :
    (faceW C x wt ops B d).1.length ≤ 14 * (faceWalk x d).length := by
  unfold faceW
  rw [← List.length_reverse (as := faceWalk x d)]
  generalize (faceWalk x d).reverse = u
  match u with
  | dR :: dL :: l =>
    have h1 := length_pairBankW_le C x wt ops B dR dL
    have h2 := length_pairsRestW_le C x wt ops B l (pairBankW C x wt ops B dR dL).2
    simp only [List.length_append, List.length_cons]
    omega
  | [] => simp
  | [_] => simp

theorem length_facesW_le : ∀ ds : List (Fin (board D x).dartCount),
    (facesW C x wt ops B ds).length ≤ 14 * (ds.flatMap (faceWalk x)).length
  | [] => by simp [facesW]
  | d :: ds => by
    have h1 := length_faceW_le C x wt ops B d
    have h2 := length_facesW_le ds
    simp only [facesW, List.flatMap_cons, List.length_append]
    omega

/-- **The contents of the faces of `D₀` have at most `14|E|` bank wires.** -/
theorem length_entranceBanks_le : (entranceBanks C x wt ops B).length ≤ 14 * edges D x := by
  classical
  have h := length_facesW_le C x wt ops B (faceStarts x)
  have hw : ((faceStarts x).flatMap (faceWalk x)).length ≤ edges D x :=
    length_le_of_unshaded x _ (nodup_flatten_faceWalks x) fun d hd => unshaded_of_mem_walks x hd
  unfold entranceBanks
  omega

/-- **The program of `D₀` with a leaf for each bank wire has at most `18|E|` nodes**: at most `4|E|` nodes of `D₀`
and at most `14|E|` leaves of bank wires. -/
theorem entranceWithForms_programNodes_le :
    (entranceWithForms C x wt ops B (entranceBanks C x wt ops B)).programNodes ≤ 18 * edges D x := by
  have h1 := length_entranceBanks_le C x wt ops B
  have h2 := entrance_programNodes_le C x wt
  have e : (entranceWithForms C x wt ops B (entranceBanks C x wt ops B)).program =
      (entranceAt C x wt).program ++
        (entranceBanks C x wt ops B).map fun b => .letter (K.wire b).1 (K.wire b).2 := by
    obtain ⟨d₀, ds, hS⟩ := faceStarts_cons x
    unfold entranceWithForms
    rw [hS]
    show (facesStep C x wt ops B _ true (d₀ :: ds) (entranceBase C x wt K _)).1.program = _
    rw [(facesStep_first_val C x wt K ops B _ d₀ ds (entranceBase C x wt K _)).1.program]
    rfl
  unfold Record.programNodes at h2 ⊢
  rw [e, List.length_append, List.length_map]
  omega

/-! ## The wires of the forms written by the steps -/

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

variable (banks : List ℕ)

/-- The program of a record agrees with the program of `D₀` on its nodes. -/
def ProgramAgrees (r : Record) : Prop :=
  ∀ p < (entranceAt C x wt).program.length, r.program.word p = (entranceAt C x wt).program.word p

omit ops B in
variable {C x wt} in
theorem ProgramAgrees.ext {r r' : Record} (h : ProgramAgrees C x wt r) (e : Extends r r') : ProgramAgrees C x wt r' :=
  fun p hp => by rw [e.program]; exact h p hp

theorem sectorStep_program (s : Bool) (key m o k : ℕ) (r : Record) :
    Extends r (sectorStep C x wt ops B banks s key m o k r).1 :=
  (sectorStep_val C x wt K ops B banks s key m o k r).1.1

theorem dartStep_program (d : Fin (board D x).dartCount) (r : Record) :
    Extends r (dartStep C x wt ops B banks d r).1 := (dartStep_val C x wt K ops B banks d r).1.1

theorem pairStep_program (dR dL : Fin (board D x).dartCount) (r : Record) :
    Extends r (pairStep C x wt ops B banks dR dL r).1 := (pairStep_val C x wt K ops B banks dR dL r).1.1

/-- **The wires of the form of a sector** are those read off (`sectorW`). -/
theorem sectorStep_sides (s : Bool) (key m o k : ℕ) (r : Record)
    (hw : ∀ p, (p = o + m + (k + 1) ∨ p = o + 2 * m) →
      r.program.word p = (entranceAt C x wt).program.word p) :
    ((sectorStep C x wt ops B banks s key m o k r).2.right, (sectorStep C x wt ops B banks s key m o k r).2.left) =
      (sectorW C x wt ops B s key m o k).2 := by
  unfold sectorStep sectorW
  split_ifs
  · rfl
  · rfl
  · simp only [rotStep, rotateForm, boxStep, Record.pushExprs_program, hw _ (Or.inl rfl), rotW]
  · simp only [closeStep, juxtStep, rotStep, rotateForm, boxStep, Record.pushExprs_program, hw _ (Or.inr rfl),
      rotW, gatherW]

theorem banks_site_lt (v : PublicExteriorSite (seedGraph x)) {j : ℕ} (hj : j < nodesPerSite (halfDegree x v)) :
    siteOffset x v + j < (entranceAt C x wt).program.length :=
  (efWord_of_get C x wt _ _ (efProgram_node C x wt v j hj)).1

theorem banks_keepDual_lt (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    dartKeepDual x d < (entranceAt C x wt).program.length := by
  have hk := ef_sectorIndex_lt x d hd
  rw [← ef_dartSite_eq] at hk
  unfold dartKeepDual keepDual
  split_ifs
  · exact banks_site_lt C x wt _ (by unfold nodesPerSite; omega)
  · rw [Nat.add_assoc]; exact banks_site_lt C x wt _ (by unfold nodesPerSite; omega)
  · rw [show siteOffset x (dartSite x d) + 3 * halfDegree x (dartSite x d) - 1 + sectorIndex x d =
      siteOffset x (dartSite x d) + (3 * halfDegree x (dartSite x d) - 1 + sectorIndex x d) by omega]
    exact banks_site_lt C x wt _ (by unfold nodesPerSite; omega)

/-- **The wires of the form of the sector of an unshaded dart** are those read off (`dartW`). -/
theorem dartStep_sides (d : Fin (board D x).dartCount) (hd : icol x d = false) (r : Record)
    (hr : ProgramAgrees C x wt r) :
    ((dartStep C x wt ops B banks d r).2.right, (dartStep C x wt ops B banks d r).2.left) = (dartW C x wt ops B d).2 := by
  have hk := ef_sectorIndex_lt x d hd
  rw [← ef_dartSite_eq] at hk
  refine sectorStep_sides C x wt ops B banks _ _ _ _ _ r fun p hp => hr p ?_
  rcases hp with rfl | rfl
  · rw [Nat.add_assoc]; exact banks_site_lt C x wt _ (by unfold nodesPerSite; omega)
  · exact banks_site_lt C x wt _ (by unfold nodesPerSite; omega)

/-- **The wires of the form of a pair of sectors** are those read off (`pairBankW`). -/
theorem pairStep_sides (dR dL : Fin (board D x).dartCount) (hR : icol x dR = false) (hL : icol x dL = false)
    (r : Record) (hr : ProgramAgrees C x wt r) :
    ((pairStep C x wt ops B banks dR dL r).2.right, (pairStep C x wt ops B banks dR dL r).2.left) =
      (pairBankW C x wt ops B dR dL).2 := by
  set e := rotStep ops (dartKeepDual x dR) 1
    (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r) with he
  have heok := rotStep_ok K ops (dartKeepDual x dR) 1
    (boxStep_ok K banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r).1
  have hre : ProgramAgrees C x wt e.1 := hr.ext heok.1.1
  have hsR := dartStep_sides C x wt ops B banks dR hR e.1 hre
  set sR := dartStep C x wt ops B banks dR e.1 with hsRdef
  have hsRok := dartStep_program C x wt ops B banks dR e.1
  set c₁ := closeStep 1 (dartKeep x dR) (juxtStep banks (bankBase C x wt) ops e.2 sR) with hc₁
  have hc₁ok : Extends r c₁.1 := by
    have hj := juxtStep_ok K banks (bankBase C x wt) ops e.2 (r := e.1) (rf := sR) ⟨hsRok, ?_⟩ heok.1.2
    · exact heok.1.1.trans (closeStep_ok K 1 (dartKeep x dR) hj.1).1.1
    · exact (dartStep_val C x wt K ops B banks dR e.1).1.2
  set r₁ := rotStep ops (dartKeepDual x dL) 1 c₁ with hr₁
  have hr₁e : Extends r r₁.1 := hc₁ok.trans ⟨_, rfl⟩
  have hsL := dartStep_sides C x wt ops B banks dL hL r₁.1 (hr.ext hr₁e)
  replace hsR := Prod.ext_iff.mp hsR
  replace hsL := Prod.ext_iff.mp hsL
  dsimp only at hsR hsL
  have wB : (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r).1.program =
      r.program := Record.pushExprs_program _ _
  have wL : c₁.1.program.word (dartKeepDual x dL) = (entranceAt C x wt).program.word (dartKeepDual x dL) :=
    hr.ext hc₁ok _ (banks_keepDual_lt C x wt dL hL)
  have k1 : ((pairStep C x wt ops B banks dR dL r).2.right, (pairStep C x wt ops B banks dR dL r).2.left) =
      gatherW ops r₁.2.right r₁.2.left (dartStep C x wt ops B banks dL r₁.1).2.right
        (dartStep C x wt ops B banks dL r₁.1).2.left := rfl
  have k2 : (r₁.2.right, r₁.2.left) = rotW C x wt ops (dartKeepDual x dL) c₁.2.right c₁.2.left := by
    show (c₁.2.right.map _, c₁.2.left.map _) = _
    rw [wL]; rfl
  have k3 : (c₁.2.right, c₁.2.left) = gatherW ops e.2.right e.2.left sR.2.right sR.2.left := rfl
  have k4 : (e.2.right, e.2.left) = rotW C x wt ops (dartKeepDual x dR) B.eR B.eL := by
    show (B.eR.map _, B.eL.map _) = _
    rw [wB, hr _ (banks_keepDual_lt C x wt dR hR)]; rfl
  replace k2 := Prod.ext_iff.mp k2
  replace k3 := Prod.ext_iff.mp k3
  replace k4 := Prod.ext_iff.mp k4
  dsimp only at k2 k3 k4
  rw [k1, hsL.1, hsL.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, hsR.1, hsR.2]
  rfl

end Instance

end SymPlGH.Paper.Section14Record
