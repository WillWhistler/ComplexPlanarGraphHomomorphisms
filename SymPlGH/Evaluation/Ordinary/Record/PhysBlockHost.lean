module

public import SymPlGH.Evaluation.Ordinary.Record.PhysFamComm
public import SymPlGH.Evaluation.Ordinary.Record.StateGens
public import SymPlGH.Evaluation.Ordinary.Record.PhysStateTables
public import SymPlGH.Evaluation.Ordinary.Record.Notation

/-!
# The collected blocks of the physical record tables are the states of their lines beside the identity of `A`

See Lemmas 17.27 and 17.9.

On the coordinates of a list of letters followed by a letter, the columns of the letters of the list on the left of
the identity of the letter (`colHost`) compress, through isometric charts of the letters, to the compressed columns on
the left of the identity (`colHost_compress`). The map of the state palette of a matrix is its compression by the charts
of the letters (`stateGenMat_val`), and on the coordinates of the palette words the columns beside the identity are the
map `hostMap` of these columns (`colHost_wordEquiv`). The presented matrix of a collected block is the line vectors of
its lines beside the identity of `A` when the class vectors of `A` are complete (`block_wordVec_colHost`). In presented
tables whose matrices read in `ℂ` are the presented matrices, the coupon of a collected block is therefore these columns
on the words of the coupon (`presMat_block`), and the physical record tables are such tables (`physMatC_block`). So the
map of the state palette of the coupon of a collected block of the physical record tables is `hostMap` of the
compressed line vectors (`physStateBlock_hostMap`), and the coupon satisfies the law of the controlled projectors at its
sort ports whatever the controlled projectors (`physLegLaw_block`, through `physLegLaw_host`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp CodeLegs
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

/-! ## Columns beside a letter -/

section Hosts

variable {n : ℕ} (d : Fin n → ℕ)

/-- **Columns beside a letter**: from the coordinates of a letter to those of a list followed by the letter, the columns
of the letters of the list on the left of the identity of the letter. -/
def colHost (c : ∀ y, Matrix (Fin (d y)) Unit ℂ) (x : Fin n) :
    ∀ ls : List (Fin n), Matrix (WordIdx d (ls ++ [x])) (WordIdx d [x]) ℂ
  | [] => (1 : Matrix (WordIdx d [x]) (WordIdx d [x]) ℂ)
  | y :: ls => (c y ⊗ₖ colHost c x ls) * ofEquiv (Equiv.uniqueProd (WordIdx d [x]) Unit).symm

variable {d}

/-- The unit constraint passes a matrix on its right. -/
theorem unitor_mul {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (M : Matrix α β ℂ) :
    ofEquiv (Equiv.uniqueProd α Unit).symm * M =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ M) * ofEquiv (Equiv.uniqueProd β Unit).symm := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨u, a⟩ b
  simp [Matrix.kroneckerMap_apply]

/-- **The columns beside a letter compress through isometric charts** to the compressed columns beside the letter. -/
theorem colHost_compress {d' : Fin n → ℕ} (ι : ∀ y, Matrix (Fin (d y)) (Fin (d' y)) ℂ)
    (c : ∀ y, Matrix (Fin (d y)) Unit ℂ) (x : Fin n) (hx : (ι x)ᴴ * ι x = 1) :
    ∀ ls : List (Fin n), (wordIsoChart ι (ls ++ [x]))ᴴ * colHost d c x ls * wordIsoChart ι [x] =
      colHost d' (fun y => (ι y)ᴴ * c y) x ls
  | [] => by
    show (ι x ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ * (1 : Matrix (WordIdx d [x]) (WordIdx d [x]) ℂ) *
        (ι x ⊗ₖ (1 : Matrix Unit Unit ℂ)) = (1 : Matrix (WordIdx d' [x]) (WordIdx d' [x]) ℂ)
    rw [Matrix.mul_one, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hx, Matrix.one_mul,
      one_kronecker_one]
  | y :: ls => by
    have ih := colHost_compress ι c x hx ls
    have e := unitor_mul (α := WordIdx d [x]) (β := WordIdx d' [x]) (wordIsoChart ι [x])
    show (ι y ⊗ₖ wordIsoChart ι (ls ++ [x]))ᴴ *
        ((c y ⊗ₖ colHost d c x ls) * ofEquiv (Equiv.uniqueProd (WordIdx d [x]) Unit).symm) * wordIsoChart ι [x] =
      (((ι y)ᴴ * c y) ⊗ₖ colHost d' (fun y => (ι y)ᴴ * c y) x ls) *
        ofEquiv (Equiv.uniqueProd (WordIdx d' [x]) Unit).symm
    rw [Matrix.mul_assoc, Matrix.mul_assoc, e, ← ih, conjTranspose_kronecker, ← Matrix.mul_assoc (c y ⊗ₖ _),
      ← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_assoc]

/-- The coordinates of a list with a head letter, read in those of its palette word. -/
theorem wordEquiv_symm_cons {ι' : Type} (F : Alphabet (Option ι')) (σ : Fin n → Option ι') (y : Fin n)
    (l : List (Fin n)) (a : Index F.dim (.letter (σ y))) (i : Index F.dim (ofList σ l)) :
    (wordEquiv F σ (y :: l)).symm (a, i) = (a, (wordEquiv F σ l).symm i) :=
  rfl

/-- **On the coordinates of the palette words the columns beside a letter are `hostMap`**, in any alphabet with the
coordinates of the palette. -/
theorem colHost_wordEquiv {ι' : Type} (F : Alphabet (Option ι')) {Gen : Word (Option ι') → Word (Option ι') → Type}
    (rd : ∀ {X Y : Word (Option ι')}, Gen X Y → Mat F.dim X Y) (σ' : Fin n → ι')
    (s : ∀ y : Fin n, Mat F.dim .empty (.letter (some (σ' y)))) (x : Fin n) :
    ∀ ls : List (Fin n),
      (colHost (physDim F (someL σ')) s x ls).submatrix (wordEquiv F (someL σ') (ls ++ [x])).symm
        (wordEquiv F (someL σ') [x]).symm = hostMap (F := Alphabet.mk F.dim Gen rd) σ' s x ls
  | [] => by
    ext ⟨a, u⟩ ⟨b, v⟩
    simp [colHost, hostMap, wordEquiv, Matrix.one_apply]
  | y :: ls => by
    have ih := colHost_wordEquiv F rd σ' s x ls
    ext ⟨a, i⟩ ⟨b, v⟩
    have e := congrFun (congrFun ih i) (b, v)
    rw [submatrix_apply] at e
    show colHost (physDim F (someL σ')) s x (y :: ls) ((wordEquiv F (someL σ') (y :: (ls ++ [x]))).symm (a, i))
        ((wordEquiv F (someL σ') [x]).symm (b, v)) =
      ((s y ⊗ₖ hostMap (F := Alphabet.mk F.dim Gen rd) σ' s x ls) *
        ofEquiv (Equiv.uniqueProd (Index F.dim (ofList (someL σ') [x])) Unit).symm) (a, i) (b, v)
    rw [wordEquiv_symm_cons]
    show (((s y ⊗ₖ colHost (physDim F (someL σ')) s x ls) *
        ofEquiv (Equiv.uniqueProd (WordIdx (physDim F (someL σ')) [x]) Unit).symm)
          (a, (wordEquiv F (someL σ') (ls ++ [x])).symm i) ((wordEquiv F (someL σ') [x]).symm (b, v))) = _
    rw [mul_ofEquiv, mul_ofEquiv, Matrix.submatrix_apply, Matrix.submatrix_apply]
    simp only [id_eq, Equiv.uniqueProd_symm_apply, kroneckerMap_apply]
    rw [← e]

end Hosts

/-! ## The maps of the state palette as compressions -/

section State

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : Palette.PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {n : ℕ} (σ' : Fin n → CompiledLetter L.period) (dW : Fin n → ℕ)
  (eL : ∀ x, Fin (dW x) ≃ Index (Palette.lineExtAlph P words).dim (Palette.letterWordL P (some (σ' x))))

/-- **The map of the state palette of a matrix is its compression by the charts of the letters**, read in the
coordinates of the palette words, when the matrix read on the realized words is a generated map. -/
theorem stateGenMat_val (u v : List (Fin n)) (N : Matrix (WordIdx dW v) (WordIdx dW u) ℂ)
    (hmem : N.submatrix (stateRealIdx P words (someL σ') dW eL v).symm (stateRealIdx P words (someL σ') dW eL u).symm ∈
      (Palette.lineExtAlph P words).homSpan (Palette.rL P words (ofList (someL σ') u))
        (Palette.rL P words (ofList (someL σ') v))) :
    (stateGenMat P words (someL σ') dW eL u v N).1 =
      ((wordIsoChart (stateChart P words (someL σ') dW eL) v)ᴴ * N *
          wordIsoChart (stateChart P words (someL σ') dW eL) u).submatrix
        (stateWordIdx P words (someL σ') v).symm (stateWordIdx P words (someL σ') u).symm := by
  have hc : ∀ w : List (Fin n), Palette.stateChartL P words (ofList (someL σ') w) =
      (wordIsoChart (stateChart P words (someL σ') dW eL) w).submatrix (stateRealIdx P words (someL σ') dW eL w).symm
        (stateWordIdx P words (someL σ') w).symm := by
    intro w
    rw [wordIsoChart_stateChart, submatrix_submatrix]
    ext i j
    simp
  unfold stateGenMat
  rw [dite_eq_left hmem]
  show (Palette.stateChartL P words (ofList (someL σ') v))ᴴ *
      N.submatrix (stateRealIdx P words (someL σ') dW eL v).symm (stateRealIdx P words (someL σ') dW eL u).symm *
        Palette.stateChartL P words (ofList (someL σ') u) = _
  rw [hc, hc, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

/-- **The map of the state palette of the columns beside a letter is `hostMap` of the compressed columns.** -/
theorem stateGenMat_colHost {Gen : Word (Palette.PLetter L.period) → Word (Palette.PLetter L.period) → Type}
    (rd : ∀ {X Y : Word (Palette.PLetter L.period)}, Gen X Y → Mat (Palette.statePalette P words).dim X Y)
    (col : ∀ y, Matrix (Fin (dW y)) Unit ℂ) (x : Fin n) (ls : List (Fin n))
    (hmem : (colHost dW col x ls).submatrix (stateRealIdx P words (someL σ') dW eL (ls ++ [x])).symm
        (stateRealIdx P words (someL σ') dW eL [x]).symm ∈
      (Palette.lineExtAlph P words).homSpan (Palette.rL P words (ofList (someL σ') [x]))
        (Palette.rL P words (ofList (someL σ') (ls ++ [x])))) :
    (stateGenMat P words (someL σ') dW eL [x] (ls ++ [x]) (colHost dW col x ls)).1 =
      hostMap (F := Alphabet.mk (Palette.statePalette P words).dim Gen rd) σ'
        (fun y => (stateChart P words (someL σ') dW eL y)ᴴ * col y) x ls := by
  rw [stateGenMat_val P words σ' dW eL _ _ _ hmem,
    colHost_compress (stateChart P words (someL σ') dW eL) col x (stateChart_iso P words (someL σ') dW eL x) ls]
  exact colHost_wordEquiv (Palette.statePalette P words) rd σ' _ x ls

/-- The map of the state palette of a matrix carried along equalities of the lists. -/
theorem stateGenMat_listCast {x : Fin n} {ls u v : List (Fin n)} (hu : [x] = u) (hv : ls ++ [x] = v)
    (N : Matrix (WordIdx dW (ls ++ [x])) (WordIdx dW [x]) ℂ) :
    (stateGenMat P words (someL σ') dW eL u v
        (Ribbon.listCast (X := fun u v => Matrix (WordIdx dW v) (WordIdx dW u) ℂ) hu hv N)).1 =
      Ribbon.listCast (X := fun u v => Mat (Palette.statePalette P words).dim (ofList (someL σ') u)
          (ofList (someL σ') v)) hu hv (stateGenMat P words (someL σ') dW eL [x] (ls ++ [x]) N).1 := by
  subst hu hv
  rfl

/-- Membership of a matrix read on the realized words carried along equalities of the lists. -/
theorem realMem_listCast {x : Fin n} {ls u v : List (Fin n)} (hu : [x] = u) (hv : ls ++ [x] = v)
    (N : Matrix (WordIdx dW (ls ++ [x])) (WordIdx dW [x]) ℂ)
    (h : (Ribbon.listCast (X := fun u v => Matrix (WordIdx dW v) (WordIdx dW u) ℂ) hu hv N).submatrix
        (stateRealIdx P words (someL σ') dW eL v).symm (stateRealIdx P words (someL σ') dW eL u).symm ∈
      (Palette.lineExtAlph P words).homSpan (Palette.rL P words (ofList (someL σ') u))
        (Palette.rL P words (ofList (someL σ') v))) :
    N.submatrix (stateRealIdx P words (someL σ') dW eL (ls ++ [x])).symm
        (stateRealIdx P words (someL σ') dW eL [x]).symm ∈
      (Palette.lineExtAlph P words).homSpan (Palette.rL P words (ofList (someL σ') [x]))
        (Palette.rL P words (ofList (someL σ') (ls ++ [x]))) := by
  subst hu hv
  exact h

end State

/-! ## The presented matrix of a collected block -/

section Block

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {ρ : CompiledRoles T N W} {dim : Fin T.letters → ℕ} {nC : ℕ} (cc : ClassCoords ρ (𝕜 := ℂ) dim nC)

/-- The product vector of a word on a list of letters carried along an equality of the lists. -/
theorem wordVec_cast (w : List (CompiledLetter N)) {v v' : List (Fin T.letters)} (h : v = v') (cs : List (Fin nC))
    (y : WordIdx dim v') :
    wordVec cc w v' cs y = wordVec cc w v cs ((Equiv.cast (congrArg (WordIdx dim) h)).symm y) := by
  subst h
  rfl

/-- The product vector of a word with a head letter followed by a word, on a list with the letter of the head. -/
theorem wordVec_cons_append (a : CompiledLetter N) (w v : List (CompiledLetter N)) (x z : List (Fin T.letters))
    (cs : List (Fin nC)) (i : Fin (dim (ρ.letter a))) (j : WordIdx dim (x ++ z)) :
    wordVec cc (a :: w ++ v) (ρ.letter a :: x ++ z) cs (i, j) =
      letterVec cc a cs i * wordVec cc (w ++ v) (x ++ z) (restClasses a cs) j :=
  wordVec_cons cc a (w ++ v) (x ++ z) cs i j

/-- The presented matrix of a collected block on lists of letters and coordinates equal to those of its lines. -/
theorem block_wordVec_colHost_of (col : ∀ y, Matrix (Fin (dim y)) Unit ℂ)
    (hcol : ∀ ℓ i, col (ρ.letter (CompiledLetter.ofLine ℓ)) i () = cc.line ℓ i)
    (hcomp : ∀ a b : Fin (dim (ρ.letter .even)),
      ∑ C, cc.sort .even C a * star (cc.sort .even C b) = if a = b then 1 else 0) :
    ∀ (l : List (LineLetter N)) (w : List (CompiledLetter N)) (ls : List (Fin T.letters)),
      w = l.map CompiledLetter.ofLine → ls = l.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) →
      (Matrix.of fun y i => ∑ C, wordVec cc (w ++ [.even]) (ls ++ [ρ.letter .even]) [C] y *
        star (wordVec cc [.even] [ρ.letter .even] [C] i)) = colHost dim col (ρ.letter .even) ls
  | [], w, ls, hw, hls => by
    subst hw hls
    ext ⟨a, u⟩ ⟨b, v⟩
    show (∑ C, wordVec cc [.even] [ρ.letter .even] [C] (a, u) * star (wordVec cc [.even] [ρ.letter .even] [C] (b, v))) =
      (1 : Matrix (WordIdx dim [ρ.letter .even]) (WordIdx dim [ρ.letter .even]) ℂ) (a, u) (b, v)
    simp only [wordVec, letterVec, dite_true, Fin.cast_eq_self, mul_one]
    rw [hcomp a b, Matrix.one_apply]
    simp [Prod.ext_iff]
  | ℓ :: l, w, ls, hw, hls => by
    cases w with
    | nil => exact absurd hw (List.cons_ne_nil _ _).symm
    | cons a w =>
    cases ls with
    | nil => exact absurd hls (List.cons_ne_nil _ _).symm
    | cons b ls =>
    simp only [List.map_cons, List.cons.injEq] at hw hls
    obtain ⟨rfl, hw⟩ := hw
    obtain ⟨rfl, hls⟩ := hls
    have ih := block_wordVec_colHost_of col hcol hcomp l w ls hw hls
    rw [colHost]
    ext ⟨y₁, y'⟩ i
    have e := congrFun (congrFun ih y') i
    simp only [Matrix.of_apply] at e
    rw [mul_ofEquiv, submatrix_apply, Matrix.of_apply]
    simp only [id_eq, Equiv.uniqueProd_symm_apply, kroneckerMap_apply, PUnit.default_eq_unit]
    rw [← e, hcol ℓ y₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [wordVec_cons_append]
    simp only [letterVec, restClasses]
    ring

/-- **The presented matrix of a collected block is the line vectors of its lines beside the identity of `A`**, when
the line vectors are the columns of the line letters and the class vectors of `A` are complete. -/
theorem block_wordVec_colHost (col : ∀ y, Matrix (Fin (dim y)) Unit ℂ)
    (hcol : ∀ ℓ i, col (ρ.letter (CompiledLetter.ofLine ℓ)) i () = cc.line ℓ i)
    (hcomp : ∀ a b : Fin (dim (ρ.letter .even)),
      ∑ C, cc.sort .even C a * star (cc.sort .even C b) = if a = b then 1 else 0) :
    ∀ l : List (LineLetter N),
      (Matrix.of fun y i => ∑ C, wordVec cc (l.map CompiledLetter.ofLine ++ [.even])
          (l.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even]) [C] y *
        star (wordVec cc [.even] [ρ.letter .even] [C] i)) =
      colHost dim col (ρ.letter .even) (l.map fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) :=
  fun l => block_wordVec_colHost_of cc col hcol hcomp l _ _ rfl rfl

end Block

/-! ## The collected blocks of presented tables -/

section Presented

variable {N : ℕ} {W : Type} [Fintype W] (L : PlanarCounting.Statement.ExactFieldPresentation)
  (dimC : CompiledLetter N → ℕ) (words : W → List (LineLetter N)) (mat : PresMats N W dimC words L.K)
  (readers : Fin (Fintype.card (CompiledLetter N)) → ℕ)
  (tag : ∀ a, Fin (readers a) → Matrix (Fin (presDim N dimC a)) (Fin (presDim N dimC a)) L.K)
  (complete : ∀ a, ∑ i, tag a i = 1) (F₀ : PlanarCounting.Statement.ExactFieldPresentation) {nC : ℕ}
  (sv : (a : CompiledLetter N) → Fin nC → Fin (dimC a) → ℂ) (lv : (a : CompiledLetter N) → Fin (dimC a) → ℂ)
  (U : Fin nC → Fin nC → ℂ) (wt : LineLetter N → Fin nC → ℂ) (κ : L.K →+* ℂ)

set_option hygiene false in
local notation "TP" => presTables L dimC words mat readers tag complete
set_option hygiene false in
local notation "ρP" => presRoles L dimC words mat readers tag complete
set_option hygiene false in
local notation "ccProgram" =>
  presCoords F₀ dimC words (fun _ => 0) (fun _ => 1) (fun _ _ => 1) (fun _ => Fintype.sum_unique _) sv lv

/-- The input word of the coupon of a collected block of presented tables is its sort letter. -/
theorem presBlock_input (w : W) : [(ρP).letter .even] = (TP).signature.input ((ρP).coupon (.block w)) := by
  rw [(ρP).input_eq]
  rfl

/-- The output word of the coupon of a collected block of presented tables is its lines followed by its sort letter. -/
theorem presBlock_output (w : W) :
    (words w).map (fun ℓ => (ρP).letter (CompiledLetter.ofLine ℓ)) ++ [(ρP).letter .even] =
      (TP).signature.output ((ρP).coupon (.block w)) := by
  rw [(ρP).output_eq]
  show _ = (((words w).map CompiledLetter.ofLine ++ [CompiledLetter.even]).map (ρP).letter)
  rw [List.map_append, List.map_map]
  rfl

/-- **The line vectors of the letters of presented tables**, as columns. -/
def presLineCol (y : Fin (TP).letters) : Matrix (Fin ((TP).dim y)) Unit ℂ :=
  Matrix.of fun i _ => lv ((compiledLetterIdx N).symm y) i

/-- **The coupon of a collected block of presented tables** is the line vectors of its lines beside the identity of
`A`, when its matrix read in `ℂ` is the presented matrix of its role and the class vectors of `A` are complete. -/
theorem presMat_block
    (hmat : ∀ c, ((TP).mat c).map κ = presEntryMat F₀ dimC words sv lv U wt ((presRoleIdx N W).symm c))
    (hsv : ∀ a b : Fin (dimC ((compiledLetterIdx N).symm (compiledLetterIdx N .even))),
      ∑ C, sv _ C a * star (sv _ C b) = if a = b then 1 else 0) (w : W) :
    ((TP).mat ((ρP).coupon (.block w))).map κ =
      Ribbon.listCast (X := fun u v => Matrix (WordIdx (TP).dim v) (WordIdx (TP).dim u) ℂ)
        (presBlock_input L dimC words mat readers tag complete w)
        (presBlock_output L dimC words mat readers tag complete w)
        (colHost (TP).dim (presLineCol L dimC words mat readers tag complete lv) ((ρP).letter .even)
          ((words w).map fun ℓ => (ρP).letter (CompiledLetter.ofLine ℓ))) := by
  have hcast : ∀ {u v u' v' : List (Fin (TP).letters)} (hu : u = u') (hv : v = v')
      (M : Matrix (WordIdx (TP).dim v) (WordIdx (TP).dim u) ℂ) y i,
      Ribbon.listCast (X := fun u v => Matrix (WordIdx (TP).dim v) (WordIdx (TP).dim u) ℂ) hu hv M y i =
        M ((Equiv.cast (congrArg (WordIdx (TP).dim) hv)).symm y)
          ((Equiv.cast (congrArg (WordIdx (TP).dim) hu)).symm i) := by
    intro u v u' v' hu hv M y i
    subst hu hv
    rfl
  have key : ∀ (k : CompiledRole N W) (hk : k = .block w)
      (y : WordIdx (presDim N dimC) ((k.output words).map (compiledLetterIdx N)))
      (i : WordIdx (presDim N dimC) (k.input.map (compiledLetterIdx N))),
      presEntryMat F₀ dimC words sv lv U wt k y i =
        ∑ C, wordVec ccProgram ((words w).map CompiledLetter.ofLine ++ [.even])
            ((k.output words).map (compiledLetterIdx N)) [C] y *
          star (wordVec ccProgram [.even] (k.input.map (compiledLetterIdx N)) [C] i) := by
    intro k hk
    subst hk
    intro y i
    rfl
  have hk : (presRoleIdx N W).symm ((ρP).coupon (.block w)) = .block w :=
    (presRoleIdx N W).symm_apply_apply _
  ext y i
  rw [hcast, hmat, key _ hk y i]
  have hB := congrFun (congrFun (block_wordVec_colHost ccProgram (presLineCol L dimC words mat readers tag complete lv)
    (fun _ _ => rfl) hsv (words w))
    ((Equiv.cast (congrArg (WordIdx (TP).dim) (presBlock_output L dimC words mat readers tag complete w))).symm y))
    ((Equiv.cast (congrArg (WordIdx (TP).dim) (presBlock_input L dimC words mat readers tag complete w))).symm i)
  refine Eq.trans ?_ hB
  refine Finset.sum_congr rfl fun C _ => ?_
  exact congrArg₂ (· * ·) (wordVec_cast ccProgram _ (presBlock_output L dimC words mat readers tag complete w) [C] y)
    (congrArg star (wordVec_cast ccProgram _ (presBlock_input L dimC words mat readers tag complete w) [C] i))

end Presented

/-! ## The collected blocks of the physical record tables -/

namespace Ribbon

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Geometry Strand
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette RoleParity)

section Physical

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

open scoped Notation.SPal

/-- **The line vectors of the letters** of the physical record tables, as columns. -/
def physLineCol (y : Fin (physTables T R).letters) : Matrix (Fin ((physTables T R).dim y)) Unit ℂ :=
  Matrix.of fun i _ => physLv Lf hdiag scale frt hr₀ hrh₀ hW₀ (physLetterT T R y) i

/-- **The class vectors of `A` on the coordinates of the tables are complete.** -/
theorem physSv_even_complete (a' : CompiledLetter Lf.period) (h : a' = .even)
    (a b : Fin (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀ a')) :
    ∑ C, physSv Lf hdiag scale frt hr₀ hrh₀ hW₀ a' C a * star (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀ a' C b) =
      if a = b then 1 else 0 := by
  subst h
  have hz : ∀ z w : Fin Lf.order, ∑ C : Fin Lf.order, (1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) z C *
      star ((1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) w C) = if z = w then 1 else 0 := by
    intro z w
    rw [Finset.sum_eq_single z (fun C _ hC => by rw [Matrix.one_apply_ne (Ne.symm hC), zero_mul])
      (fun h => absurd (Finset.mem_univ z) h), Matrix.one_apply_eq, one_mul]
    by_cases hzw : z = w
    · subst hzw
      simp
    · rw [Matrix.one_apply_ne (Ne.symm hzw)]
      simp [hzw]
  refine (hz ((Fintype.equivFin _).symm a) ((Fintype.equivFin _).symm b)).trans ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((Fintype.equivFin _).symm.injective h1) h2
  · exact absurd (congrArg (Fintype.equivFin _).symm h2) h1
  · rfl

/-- **The coupon of a collected block of the physical record tables, in the coordinates of the tables**: the line
vectors of its lines beside the identity of `A`. -/
theorem physMatC_block (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    physMatC T R ((physRoles T R).coupon (.block bw)) =
      listCast (X := fun u v => Matrix (WordIdx (physTables T R).dim v) (WordIdx (physTables T R).dim u) ℂ)
        (physBlock_input T R bw) (physBlock_output T R bw)
        (colHost (physTables T R).dim (physLineCol T R) ((physRoles T R).letter .even)
          (((physRoles T R).words bw).map fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ))) :=
  presMat_block R.L (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period)) (physMatIn T R) T.readers
    (physTag T R) (physTag_complete T R) P.field (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physU Lf) (physWt Lf) R.L.complexEmbedding (physTables_mat_map T R)
    (fun a b => physSv_even_complete _ ((compiledLetterIdx Lf.period).symm_apply_apply _) a b) bw

/-- **The coupon of a collected block of the physical record tables, read on the realized words, is a generated
map.** -/
theorem physBlock_real_mem (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    (colHost (physTables T R).dim (physLineCol T R) ((physRoles T R).letter .even)
        (((physRoles T R).words bw).map fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ))).submatrix
        (stateRealIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R)
          ((((physRoles T R).words bw).map fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ)) ++
            [(physRoles T R).letter .even])).symm
        (stateRealIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R)
          [(physRoles T R).letter .even]).symm ∈
      (Palette.lineExtAlph (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
        (Palette.rL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (ofList (someL (physLetterT T R)) [(physRoles T R).letter .even]))
        (Palette.rL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (ofList (someL (physLetterT T R))
            ((((physRoles T R).words bw).map fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ)) ++
              [(physRoles T R).letter .even]))) := by
  refine realMem_listCast (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physLetterT T R) (physTables T R).dim (physLetterIdxT T R) (physBlock_input T R bw) (physBlock_output T R bw) _ ?_
  rw [← physMatC_block T R bw]
  have hc : RoleParity (physRoleOf T R ((physRoles T R).coupon (.block bw))) := by
    rw [physRoles_roleOf_coupon T R]
    trivial
  have h := physPres_real_mem Lf hdiag scale frt hr₀ hrh₀ hW₀ _ hc
  rw [physMatC, physTables_mat_map T R]
  exact h

/-- **The map of the state palette of the coupon of a collected block** of the physical record tables is `hostMap` of
the compressed line vectors: the states of its lines beside the identity of `A`. -/
theorem physStateBlock_hostMap {Gen : Word (PLetter Lf.period) → Word (PLetter Lf.period) → Type}
    (rdG : ∀ {X Y : Word (PLetter Lf.period)}, Gen X Y → Mat (SPal).dim X Y)
    (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    (stateGenMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R)
        ((physTables T R).signature.input ((physRoles T R).coupon (.block bw)))
        ((physTables T R).signature.output ((physRoles T R).coupon (.block bw)))
        (physMatC T R ((physRoles T R).coupon (.block bw)))).1 =
      listCast (X := fun u v => Mat (Alphabet.mk (SPal).dim Gen rdG : Alphabet (PLetter Lf.period)).dim
          (ofList (someL (physLetterT T R)) u) (ofList (someL (physLetterT T R)) v))
        (physBlock_input T R bw) (physBlock_output T R bw)
        (hostMap (F := (Alphabet.mk (SPal).dim Gen rdG : Alphabet (PLetter Lf.period))) (physLetterT T R)
          (fun y => (physChart T R y)ᴴ * physLineCol T R y) ((physRoles T R).letter .even)
          (((physRoles T R).words bw).map fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ))) := by
  rw [physMatC_block T R bw, stateGenMat_listCast,
    stateGenMat_colHost (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physLetterT T R) (physTables T R).dim (physLetterIdxT T R) rdG _ _ _ (physBlock_real_mem T R bw)]

end Physical

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
