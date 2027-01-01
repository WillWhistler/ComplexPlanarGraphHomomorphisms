module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TwoLetter
public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFibres
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderLetters

/-!
# The tags of the coordinates in a gauge of the regular fibre

See Lemma 17.27.
In a gauge in which the families of the tags are diagonal (`GaugeTags`, from `exists_gauge_mult`), every coordinate
carries the index of its projection and a number among the coordinates of that index; its grade is the transition of
the frame between its labels on a typed `X`, the unit transition on a line and the grade of the index on another
letter (`gaugeGr`). The coordinates go to index tuples which carry the labels, the index and the number on one strand,
the multiplicity strand of an odd letter, the others of an odd letter being zero (`gaugeTup`); these are graded frames
on supports (`gaugeFr`). The projectors of the tags are, on a typed `X`, given projectors (the range projections of
its readers) and, on another sort letter, the diagonal indicators of the coordinates of the tag index (`gaugePt`); the
grade projectors are those of the coordinates whose index has the grade of the tag (`gaugePg`), and the coordinates
carry their tags when the projectors of `X` step the labels of the coordinates in their supports by the tags
(`gaugeTagCoords`). On one-letter words the inverse right unitor of a letter is the identification of
the word with the letter (`map_unitR_symm_eq_oneIso`), so the Kronecker operator of the readers of the gauged families
of the tags of a sort letter other than a typed `X` is the projector of the tag (`readerKron_gaugeRd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Families on one-letter words followed by the empty word -/

section Unitor

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Option ι)

/-- **The inverse right unitor of a letter is the identification of its one-letter word with the letter.** -/
theorem map_unitR_symm_eq_oneIso (x : Fin T.letters) (a c : J₀) :
    Φ.map ⟨_, mem_unitR_symm (.letter (σL x))⟩ a c = oneIso Φ σL x a c := by
  have hpt : (Pi.single (Φ.unitPt c) 1 : Φ.Idx (.empty : Word (Option ι)) c c → ℂ) = fun _ => 1 := by
    funext e
    rw [(unit_subsingleton Φ c c).elim e (Φ.unitPt c), Pi.single_eq_same]
  have key : ∀ v : Φ.Idx (.letter (σL x)) a c → ℂ,
      Φ.map ⟨_, mem_unitR_symm (.letter (σL x))⟩ a c *ᵥ v = oneIso Φ σL x a c *ᵥ v := by
    intro v
    rw [unitR_symm_mulVec, hpt, oneIso, ← Matrix.mulVec_mulVec, oneRel, ← relTensorVec_eq_mulVec]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

/-- **The right unitor of a letter is the adjoint of the identification of its one-letter word with the letter.** -/
theorem map_unitR_eq_oneIso (x : Fin T.letters) (a c : J₀) :
    Φ.map ⟨_, mem_unitR' (.letter (σL x))⟩ a c = (oneIso Φ σL x a c)ᴴ := by
  have h1 : Φ.map ⟨_, mem_unitR' (.letter (σL x))⟩ a c * oneIso Φ σL x a c = 1 := by
    rw [← map_unitR_symm_eq_oneIso]
    exact map_unitR_mul_symm a c
  calc Φ.map ⟨_, mem_unitR' (.letter (σL x))⟩ a c =
        Φ.map ⟨_, mem_unitR' (.letter (σL x))⟩ a c * (oneIso Φ σL x a c * (oneIso Φ σL x a c)ᴴ) := by
          rw [oneIso_mul_conjTranspose, Matrix.mul_one]
    _ = (oneIso Φ σL x a c)ᴴ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The identification of a one-letter word with its letter is an isometry. -/
theorem oneIso_conjTranspose_mul (x : Fin T.letters) (a c : J₀) :
    (oneIso Φ σL x a c)ᴴ * oneIso Φ σL x a c = 1 := by
  rw [← map_unitR_eq_oneIso, ← map_unitR_symm_eq_oneIso]
  exact map_unitR_mul_symm a c

/-- **A block of a letter on its word followed by the empty word, in Kronecker coordinates**: the block read through the
letter columns. -/
theorem kronAt_listEndFib (x : Fin T.letters) (b c : J₀)
    (D : Matrix (Φ.Idx (.letter (σL x)) b c) (Φ.Idx (.letter (σL x)) b c) ℂ) (t t' : Fin (pdim Φ σL x)) :
    (kronAt Φ σL [x] b c * listEndFib Φ b c D * (kronAt Φ σL [x] b c)ᴴ) (t, ()) (t', ()) =
      (letterCol Φ σL x b c * D * (letterCol Φ σL x b c)ᴴ) t t' := by
  have hK : ∀ (s : WordIdx (pdim Φ σL) [x]) (j : Φ.Idx (ofList σL [x]) b c),
      kronAt Φ σL [x] b c s j = (letterCol Φ σL x b c * (oneIso Φ σL x b c)ᴴ) s.1 j :=
    fun s j => kronAt_one_apply Φ σL x b c s j
  have hO := oneIso_conjTranspose_mul Φ σL x b c
  rw [listEndFib, map_unitR_symm_eq_oneIso, map_unitR_eq_oneIso]
  have e : (kronAt Φ σL [x] b c * (oneIso Φ σL x b c * D * (oneIso Φ σL x b c)ᴴ) *
      (kronAt Φ σL [x] b c)ᴴ) (t, ()) (t', ()) =
      (letterCol Φ σL x b c * (oneIso Φ σL x b c)ᴴ * (oneIso Φ σL x b c * D * (oneIso Φ σL x b c)ᴴ) *
        (letterCol Φ σL x b c * (oneIso Φ σL x b c)ᴴ)ᴴ) t t' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK]
  rw [e]
  refine congrFun (congrFun ?_ t) t'
  calc letterCol Φ σL x b c * (oneIso Φ σL x b c)ᴴ * (oneIso Φ σL x b c * D * (oneIso Φ σL x b c)ᴴ) *
        (letterCol Φ σL x b c * (oneIso Φ σL x b c)ᴴ)ᴴ =
      letterCol Φ σL x b c * ((oneIso Φ σL x b c)ᴴ * oneIso Φ σL x b c) * D *
        ((oneIso Φ σL x b c)ᴴ * oneIso Φ σL x b c) * (letterCol Φ σL x b c)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = letterCol Φ σL x b c * D * (letterCol Φ σL x b c)ᴴ := by rw [hO, Matrix.mul_one, Matrix.mul_one]

/-- A diagonal block read through the letter columns, at a coordinate of the block. -/
theorem letterCol_diagonal_apply (x : Fin T.letters) (b c : J₀) (f : Φ.Idx (.letter (σL x)) b c → ℂ)
    (i₀ : Φ.Idx (.letter (σL x)) b c) (t' : Fin (pdim Φ σL x)) :
    (letterCol Φ σL x b c * Matrix.diagonal f * (letterCol Φ σL x b c)ᴴ) (totEquiv Φ σL x ⟨(b, c), i₀⟩) t' =
      if totEquiv Φ σL x ⟨(b, c), i₀⟩ = t' then f i₀ else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
  · simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, letterCol, ↓reduceIte, one_mul]
    by_cases h : totEquiv Φ σL x ⟨(b, c), i₀⟩ = t'
    · rw [ite_eq_left h, ← h]
      simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      simp
  · intro i _ hi
    have hne : ¬ totEquiv Φ σL x ⟨(b, c), i₀⟩ = totEquiv Φ σL x ⟨(b, c), i⟩ := by
      rw [(totEquiv Φ σL x).apply_eq_iff_eq]
      intro e
      exact hi (eq_of_heq (Sigma.mk.inj e).2).symm
    simp [Matrix.mul_diagonal, letterCol, hne]
  · simp

/-- **The Kronecker operator of diagonal blocks of a letter on its word followed by the empty word** is the diagonal of
the blocks on the coordinates of the letter. -/
theorem readerKron_listEndFib_diagonal (x : Fin T.letters) (f : ∀ b c : J₀, Φ.Idx (.letter (σL x)) b c → ℂ) :
    readerKron Φ σL x (fun b c => listEndFib Φ b c (Matrix.diagonal (f b c))) =
      Matrix.diagonal fun s => f ((totEquiv Φ σL x).symm s).1.1 ((totEquiv Φ σL x).symm s).1.2
        ((totEquiv Φ σL x).symm s).2 := by
  ext s s'
  rcases h : (totEquiv Φ σL x).symm s with ⟨⟨b, c⟩, i₀⟩
  obtain rfl : s = totEquiv Φ σL x ⟨(b, c), i₀⟩ := (Equiv.symm_apply_eq _).mp h
  rw [readerKron_eq_entry Φ σL x _ b c _ s' (coordLabels_totEquiv Φ σL x b c i₀), kronAt_listEndFib,
    letterCol_diagonal_apply, Matrix.diagonal_apply, Equiv.symm_apply_apply]

end Unitor

/-! ## The frames and the projectors of the tags in a gauge -/

section Gauge

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} [NeZero n] {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)

omit [CommGroup G] [DecidableEq G] [NeZero n] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The compiled letter of a letter is a letter mapped to it. -/
theorem letterOf_eq_some {x : Fin T.letters} {y : CompiledLetter N} (h : letterOf ρ x = some y) :
    ρ.letter y = x := by
  classical
  unfold letterOf at h
  split_ifs at h with hx
  obtain rfl := Option.some.inj h
  exact hx.choose_spec

/-- **The gauge data of the tags** (Lemma 17.27; `exists_gauge_mult`): the families of the tags
(`tf`), diagonal in the gauge (`diag`), their indices and numbers determining the coordinates (`mult`), the projection
of the index of a coordinate nonzero at its labels (`nz`); the sort letters other than a typed `X` are tagged
(`sortTagged`) and the grades of their tag indices are the transitions of the tags (`tagGrade`), the transition of the
frame of a typed `X` between the labels of a coordinate steps the left label to the right one (`xShift`), and the
lines have one coordinate at each pair of labels they join (`lines`). -/
structure GaugeTags : Prop where
  tf : TagFamilies R Gy Tf M grOf tagged
  diag : ∀ y (g : Gy y) (a b : J₀), gg.U (.letter y) a b * Tf y g a b * (gg.U (.letter y) a b)ᴴ =
    Matrix.diagonal fun i => if fam y a b i = g then 1 else 0
  mult : ∀ y (l l' : J₀) (i j : R.Idx (.letter y) l l'), fam y l l' i = fam y l l' j →
    mult y l l' i = mult y l l' j → i = j
  nz : ∀ y (l l' : J₀) (i : R.Idx (.letter y) l l'), Tf y (fam y l l' i) l l' ≠ 0
  sortTagged : ∀ x, IsSortT ρ x → (∀ b, ρ.letter (.odd b) ≠ x) → tagged (someL σ' x)
  tagGrade : ∀ x v, IsSortT ρ x → (∀ b, ρ.letter (.odd b) ≠ x) → grOf (someL σ' x) (tagIx x v) = tagTr v
  xShift : ∀ b (l l' : J₀), R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l' → trXL b l l' • l = l'
  lines : LineDims ρ lineR (P.gauge gg).fibre (someL σ')

/-- The index of the projection of a coordinate of a total fibre in the gauge. -/
def famT (x : Fin T.letters) (s : Fin (pdim (P.gauge gg).fibre (someL σ') x)) : Gy (someL σ' x) :=
  fam (someL σ' x) _ _ ((totEquiv (P.gauge gg).fibre (someL σ') x).symm s).2

open Classical in
/-- **The projectors of the tags in the gauge**: on a typed `X` the projectors `ptX` it is given (the range projections
of its readers, Lemma 17.27), on another sort letter the diagonal indicator of the coordinates whose projection is the
tag index, on a line the identity. -/
def gaugePt (x : Fin T.letters) (v : Fin d) :
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ :=
  match letterOf ρ x with
  | some (.odd _) => ptX x v
  | _ => Matrix.diagonal fun s => if IsSortT ρ x then (if famT P gg σ' fam x s = tagIx x v then 1 else 0) else 1

open Classical in
/-- **The grade projectors of the tags in the gauge**: on a sort letter the diagonal indicator of the coordinates whose
projection has an index of the grade of the tag, on a line the identity. -/
def gaugePg (x : Fin T.letters) (v : Fin d) :
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ :=
  if IsSortT ρ x then Matrix.diagonal fun s => if grOf (someL σ' x) (famT P gg σ' fam x s) = tagTr v then 1 else 0
  else 1

/-- **The gauged family of the tags of a letter at the tag index of a tag.** -/
def gaugeRd (x : Fin T.letters) (v : Fin d) (b c : J₀) :
    Matrix (R.Idx (.letter (someL σ' x)) b c) (R.Idx (.letter (someL σ' x)) b c) ℂ :=
  gg.U (.letter (someL σ' x)) b c * Tf (someL σ' x) (tagIx x v) b c * (gg.U (.letter (someL σ' x)) b c)ᴴ

/-- **The grade of a coordinate in the gauge**: the unit transition on a line, the transition `trXL` of the frame
between its labels on a typed `X`, the grade of the index of its projection on another letter. -/
def gaugeGr (x : Fin T.letters) (l l' : J₀) (i : (P.gauge gg).fibre.Idx (.letter (someL σ' x)) l l') : G :=
  match letterOf ρ x with
  | some (.line _ _) => 1
  | some (.odd b) => trXL b l l'
  | _ => grOf (someL σ' x) (fam (someL σ' x) l l' i)

/-- **The index tuple of a coordinate in the gauge**: its labels, the index of its projection and its number, on the
multiplicity strand of an odd letter, the other strands of an odd letter zero, and on every strand of another letter. -/
def gaugeTup (x : Fin T.letters) (l l' : J₀) (i : (P.gauge gg).fibre.Idx (.letter (someL σ' x)) l l')
    (j : Fin (sOf ρ x)) : Fin n :=
  match letterOf ρ x with
  | some (.odd b) => if j.val = multIdx b then enc x (l, l', fam _ l l' i, mult _ l l' i) else 0
  | _ => enc x (l, l', fam _ l l' i, mult _ l l' i)

omit [DecidableEq G] [NeZero n] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- At a sort letter, the gauge grade of an index is the grade of its family value. -/
theorem gaugeGr_sort {x : Fin T.letters} (hx : IsSortT ρ x) (hX : ∀ b, ρ.letter (.odd b) ≠ x) (l l' : J₀)
    (i : (P.gauge gg).fibre.Idx (.letter (someL σ' x)) l l') :
    gaugeGr ρ trXL P gg σ' grOf fam x l l' i = grOf (someL σ' x) (fam _ l l' i) := by
  unfold gaugeGr
  split
  · rename_i r b h
    exact absurd (letterOf_eq_some ρ h) (hx (r, b))
  · rename_i b h
    exact absurd (letterOf_eq_some ρ h) (hX b)
  · rfl

omit [DecidableEq G] [NeZero n] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- At an odd letter, the gauge grade of every index is the transport `trXL b l l'`. -/
theorem gaugeGr_odd (b : Bool) (l l' : J₀)
    (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l') :
    gaugeGr ρ trXL P gg σ' grOf fam (ρ.letter (.odd b)) l l' i = trXL b l l' := by
  simp [gaugeGr, letterOf_letter]

omit [DecidableEq G] [NeZero n] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- At a line letter, the gauge grade of every index is `1`. -/
theorem gaugeGr_line (ℓ : LineLetter N) (l l' : J₀)
    (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l') :
    gaugeGr ρ trXL P gg σ' grOf fam (ρ.letter (CompiledLetter.ofLine ℓ)) l l' i = 1 := by
  simp [gaugeGr, letterOf_letter, CompiledLetter.ofLine]

omit [CommGroup G] [DecidableEq G] [NeZero n] [MulAction G J₀] [∀ y, Fintype (Gy y)] in
open Classical in
/-- **The projector of a tag on a letter other than a typed `X`** is diagonal. -/
theorem gaugePt_of_ne {x : Fin T.letters} (hX : ∀ b, ρ.letter (.odd b) ≠ x) (v : Fin d) :
    gaugePt ρ P gg σ' fam tagIx ptX x v = Matrix.diagonal fun s =>
      if IsSortT ρ x then (if famT P gg σ' fam x s = tagIx x v then 1 else 0) else 1 := by
  unfold gaugePt
  split
  · rename_i b h
    exact absurd (letterOf_eq_some ρ h) (hX b)
  · rfl

omit [CommGroup G] [DecidableEq G] [NeZero n] [MulAction G J₀] [∀ y, Fintype (Gy y)] in
/-- **The projector of a tag on a sort letter other than a typed `X`** is the diagonal indicator of the coordinates
of the tag index. -/
theorem gaugePt_sort {x : Fin T.letters} (hx : IsSortT ρ x) (hX : ∀ b, ρ.letter (.odd b) ≠ x) (v : Fin d) :
    gaugePt ρ P gg σ' fam tagIx ptX x v =
      Matrix.diagonal fun s => if famT P gg σ' fam x s = tagIx x v then 1 else 0 := by
  rw [gaugePt_of_ne ρ P gg σ' fam tagIx ptX hX v]
  congr 1
  funext s
  exact ite_eq_left hx

omit [CommGroup G] [DecidableEq G] [NeZero n] [MulAction G J₀] [∀ y, Fintype (Gy y)] in
/-- **The projector of a tag on a typed `X`** is the given one. -/
theorem gaugePt_odd (b : Bool) (v : Fin d) :
    gaugePt ρ P gg σ' fam tagIx ptX (ρ.letter (.odd b)) v = ptX (ρ.letter (.odd b)) v := by
  unfold gaugePt
  rw [letterOf_letter]

/-- A coordinate in the support of a diagonal matrix carries a nonzero diagonal entry. -/
theorem inSupp_diagonal {m : Type} [DecidableEq m] {f : m → ℂ} {s : m} (h : InSupp (Matrix.diagonal f) s) :
    f s ≠ 0 := by
  obtain ⟨s', h | h⟩ := h
  · by_cases hs : s = s'
    · subst hs
      rwa [Matrix.diagonal_apply_eq] at h
    · exact absurd (Matrix.diagonal_apply_ne _ hs) h
  · by_cases hs : s' = s
    · subst hs
      rwa [Matrix.diagonal_apply_eq] at h
    · exact absurd (Matrix.diagonal_apply_ne _ hs) h

omit [CommGroup G] [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- **Every letter has a strand carrying the labels, the index and the number of a coordinate.** -/
theorem gaugeTup_key (x : Fin T.letters) :
    ∃ k : Fin (sOf ρ x), ∀ (l l' : J₀) (i : (P.gauge gg).fibre.Idx (.letter (someL σ' x)) l l'),
      gaugeTup ρ P gg σ' fam mult enc x l l' i k = enc x (l, l', fam _ l l' i, mult _ l l' i) := by
  rcases h : letterOf ρ x with _ | y
  · exact ⟨⟨0, sOf_pos ρ x⟩, fun l l' i => by simp [gaugeTup, h]⟩
  · cases y with
    | odd b =>
      have hx := letterOf_eq_some ρ h
      have hb : multIdx b < sOf ρ x := by
        rw [← hx, sOf_odd]
        unfold multIdx
        split <;> omega
      exact ⟨⟨multIdx b, hb⟩, fun l l' i => by simp [gaugeTup, h]⟩
    | even => exact ⟨⟨0, sOf_pos ρ x⟩, fun l l' i => by simp [gaugeTup, h]⟩
    | line r b => exact ⟨⟨0, sOf_pos ρ x⟩, fun l l' i => by simp [gaugeTup, h]⟩

omit [CommGroup G] [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- A coordinate of a line sits at a left label and its step by the line. -/
theorem gauge_line_label (hL : LineDims ρ lineR (P.gauge gg).fibre (someL σ')) (ℓ : LineLetter N) (l l' : J₀)
    (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l') :
    l' = lineR ℓ l := by
  have hpos : 0 < Fintype.card
      ((P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l') :=
    Fintype.card_pos_iff.mpr ⟨i⟩
  rw [hL ℓ] at hpos
  by_contra h
  rw [ite_eq_right h] at hpos
  exact lt_irrefl 0 hpos

/-- **The frames of the gauge**: every coordinate on its index tuple, graded by `gaugeGr`. -/
def gaugeFr (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx) :
    GradedFramesOn (P.gauge gg).fibre (someL σ') G n (sOf ρ) :=
  tupleFramesOn (P.gauge gg).fibre (someL σ') (sOf ρ) (gaugeGr ρ trXL P gg σ' grOf fam)
    (gaugeTup ρ P gg σ' fam mult enc)
    (fun x l l' i j _ ht => by
      obtain ⟨k, hk⟩ := gaugeTup_key ρ P gg σ' fam mult enc x
      have e := congrFun ht k
      rw [hk, hk] at e
      have e' := (enc x).injective e
      simp only [Prod.mk.injEq, true_and] at e'
      exact H.mult _ l l' i j e'.1 e'.2)
    (fun x l l₁ l₂ i j hg => by
      by_cases hx : IsSortT ρ x
      · by_cases hX : ∃ b, ρ.letter (.odd b) = x
        · obtain ⟨b, rfl⟩ := hX
          rw [gaugeGr_odd ρ trXL P gg σ' grOf fam b, gaugeGr_odd ρ trXL P gg σ' grOf fam b] at hg
          exact (H.xShift b l l₁ i).symm.trans ((congrArg (· • l) hg).trans (H.xShift b l l₂ j))
        · have hX' : ∀ b, ρ.letter (.odd b) ≠ x := fun b e => hX ⟨b, e⟩
          rw [gaugeGr_sort ρ trXL P gg σ' grOf fam hx hX', gaugeGr_sort ρ trXL P gg σ' grOf fam hx hX'] at hg
          rw [H.tf.shift _ (H.sortTagged x hx hX') _ l l₁ (H.nz _ l l₁ i),
            H.tf.shift _ (H.sortTagged x hx hX') _ l l₂ (H.nz _ l l₂ j), hg]
      · obtain ⟨ℓ, rfl⟩ : ∃ ℓ : LineLetter N, ρ.letter (CompiledLetter.ofLine ℓ) = x := by
          by_contra hne
          push Not at hne
          exact hx hne
        rw [gauge_line_label ρ lineR P gg σ' H.lines ℓ l l₁ i, gauge_line_label ρ lineR P gg σ' H.lines ℓ l l₂ j])
    (sOf_pos ρ)

/-- **The coordinates carry their tags in the gauge** (Lemma 17.27): when the given projectors of a typed `X` step the
labels of the coordinates in their supports by the tags (`hptX`, the label supports of the readers of `X`), the
projectors of the letters other than a typed `X` are diagonal, a coordinate of `A` on the projector of a tag has the
grade of the tag and one of a typed `X` the transition of its frame between its labels, and a coordinate of a sort
letter in the support of the projector of a tag steps its labels by the tag. -/
theorem gaugeTagCoords (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
    (hptX : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
      (coordLabels (P.gauge gg).fibre (someL σ') (ρ.letter (.odd b)) s).2 =
        tagTr v • (coordLabels (P.gauge gg).fibre (someL σ') (ρ.letter (.odd b)) s).1) :
    TagCoords ρ tagTr trXL (gaugeFr ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc H)
      (gaugeTup ρ P gg σ' fam mult enc) (gaugePt ρ P gg σ' fam tagIx ptX) where
  diag x v s s' hX h := by
    rw [gaugePt_of_ne ρ P gg σ' fam tagIx ptX hX v] at h
    by_contra hs
    exact h (Matrix.diagonal_apply_ne _ hs)
  grade v s h := by
    have hX : ∀ b, ρ.letter (.odd b) ≠ ρ.letter .even := letter_odd_ne_even ρ
    have hf : famT P gg σ' fam (ρ.letter .even) s = tagIx (ρ.letter .even) v := by
      by_contra hf
      apply h
      rw [gaugePt_sort ρ P gg σ' fam tagIx ptX (isSortT_even ρ) hX v, Matrix.diagonal_apply_eq]
      exact ite_eq_right hf
    show gaugeGr ρ trXL P gg σ' grOf fam (ρ.letter .even) _ _ _ = tagTr v
    rw [gaugeGr_sort ρ trXL P gg σ' grOf fam (isSortT_even ρ) hX]
    exact (congrArg (grOf (someL σ' (ρ.letter .even))) hf).trans (H.tagGrade _ v (isSortT_even ρ) hX)
  gradeX b s := gaugeGr_odd ρ trXL P gg σ' grOf fam b _ _
    ((totEquiv (P.gauge gg).fibre (someL σ') (ρ.letter (.odd b))).symm s).2
  shift x v s hx h := by
    by_cases hX : ∃ b, ρ.letter (.odd b) = x
    · obtain ⟨b, rfl⟩ := hX
      rw [gaugePt_odd ρ P gg σ' fam tagIx ptX b v] at h
      exact hptX b v s h
    · have hX' : ∀ b, ρ.letter (.odd b) ≠ x := fun b e => hX ⟨b, e⟩
      have hf : famT P gg σ' fam x s = tagIx x v := by
        rw [gaugePt_sort ρ P gg σ' fam tagIx ptX hx hX' v] at h
        by_contra hf
        exact inSupp_diagonal h (ite_eq_right hf)
      rw [← H.tagGrade x v hx hX', ← hf]
      exact H.tf.shift _ (H.sortTagged x hx hX') _ _ _ (H.nz _ _ _ _)
  lineGrade ℓ s := gaugeGr_line ρ trXL P gg σ' grOf fam ℓ _ _ _

omit [DecidableEq G] in
/-- **The Kronecker operator of the gauged family of the tags of a sort letter other than a typed `X` at a tag is the
projector of the tag.** -/
theorem readerKron_gaugeRd (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx) (x : Fin T.letters)
    (hx : IsSortT ρ x) (hX : ∀ b, ρ.letter (.odd b) ≠ x) (v : Fin d) :
    readerKron (P.gauge gg).fibre (someL σ') x
        (fun b c => listEndFib (P.gauge gg).fibre b c (gaugeRd gg σ' Tf tagIx x v b c)) =
      gaugePt ρ P gg σ' fam tagIx ptX x v := by
  simp only [gaugeRd, H.diag]
  rw [readerKron_listEndFib_diagonal, gaugePt_sort ρ P gg σ' fam tagIx ptX hx hX v]
  rfl

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
