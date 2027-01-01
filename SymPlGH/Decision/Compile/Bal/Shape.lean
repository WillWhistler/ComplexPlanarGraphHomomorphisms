module

public import SymPlGH.Decision.Compile.Bal.Read
public import SymPlGH.Decision.Compile.Symbolic
public import SymPlGH.Decision.Compile.Generated
public import SymPlGH.Decision.Run.SheetCode
public import SymPlGH.Util.SharedFacts

/-!
# Shapes of word-problem certificates over a reference

Theorem 45.2 (a shape specifies the sizes, index sets, words, incidences, decomposition
trees, diagrams, integer parameters and finite lists used by the selected check) and Lemma 43.2 for
the data. A `Shape` lists

* the dimensions of the general letters (`dims`); the first `nsym` letters are symmetric, the
  others are the remainders `R_l`;
* the matrices of the certificate (`mats`): sizes and, for constants, their entries;
* the indices into `mats` of the swaps, the passages `c_{D,l}`, the maps `b : R_i B → R_j`
  (remainder codes `0` for `R₀`, `l + 1` for `R_l`), the blocks of the isometries `e_{il}`, the
  symmetric generators and the generators of the whole category, with their words;
* for finitely many pairs of words a list of diagrams (`queries`), each a token list of an
  expression in the listed maps, identities, composition, tensor products, adjoints and coherence
  maps (Lemma 43.1);
* further identities between matrix expressions (`extra`);
* the dimension `k` of the reference and the indices of the matrices of the left and right actions
  of its basis elements on the reference (code `0`) and on every letter (code `g + 1`).

Symmetric words are postfix token lists (`decW`, `canonS`). The words of the generators of the
whole category are flat code lists read at their right-nested bracketing (`canonG`): code `0` is
an empty leaf, the reference, and `g + 1` the general letter `g`. Letter codes in flat letter lists
are `0` for the reference and `g + 1` for the letter `g`. A `Model` of a shape at flat matrices `A` is a category with a flat reading whose
letter sizes, actions and projections are those of the shape (Section 43: unital commuting
actions are checked on every supplied bimodule); the data of Lemma 43.2 are read in it from the flat
matrices (`Model.P`, `Model.bs`, `Model.E`, `Model.gens`, `Model.G`, `Model.sym`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Run SymPlGH.Decision.Compile

/-- Matrix expression tokens: `(0, k, _)` the matrix `k`, `(1, n, _)` the identity of size `n`,
`(2, _, _)` product, `(3, _, _)` Kronecker product, `(4, _, _)` adjoint, `(5, _, _)` sum,
`(6, _, _)` negative. -/
abbrev MTok := ℕ × ℕ × ℕ

/-- **Shapes over a reference.** -/
abbrev Shape :=
  List ℕ × ℕ × List (ℕ × ℕ × Option (List (List NumC))) × List (List ℕ) × List (List ℕ) ×
    List (ℕ × ℕ × List ℕ × ℕ) × List (List (List (ℕ × List ℕ × ℕ))) ×
    List (List ℕ × List ℕ × ℕ) × List (List ℕ × List ℕ × ℕ) ×
    List (List ℕ × List ℕ × List (List ℕ)) × List (List MTok × List MTok) ×
    ℕ × List (List ℕ) × List (List ℕ)

/-- The right-nested word on a list of letters, without unit leaves. -/
def canonL {α : Type} : List α → Word α
  | [] => .empty
  | [a] => .letter a
  | a :: b :: l => .tensor (.letter a) (canonL (b :: l))

/-- The letters of a word. -/
def wlistL {α : Type} : Word α → List α
  | .empty => []
  | .letter a => [a]
  | .tensor U V => wlistL U ++ wlistL V

/-- The letter list of the right-nested word of `l` is `l`. -/
theorem wlistL_canonL {α : Type} : ∀ l : List α, wlistL (canonL l) = l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [canonL, wlistL, wlistL_canonL (b :: l)]

/-- The flat letter codes of a word read by `code`: `0` at the empty leaves. -/
def wcode {α : Type} (code : α → ℕ) : Word α → List ℕ
  | .empty => [0]
  | .letter a => [code a]
  | .tensor U V => wcode code U ++ wcode code V

/-- The code list of the empty word is `[0]`. -/
@[simp] theorem wcode_empty {α : Type} (code : α → ℕ) : wcode code .empty = [0] := rfl
/-- The code list of a letter is its code. -/
@[simp] theorem wcode_letter {α : Type} (code : α → ℕ) (a : α) : wcode code (.letter a) = [code a] := rfl
/-- The code list of a tensor of words is the concatenation of the code lists. -/
@[simp] theorem wcode_tensor {α : Type} (code : α → ℕ) (U V : Word α) :
    wcode code (.tensor U V) = wcode code U ++ wcode code V := rfl

/-- The code list of the right-nested word of `l` is `[0]` for the empty list and the codes of `l`
    otherwise. -/
theorem wcode_canonL {α : Type} (code : α → ℕ) : ∀ l : List α,
    wcode code (canonL l) = if l = [] then [0] else l.map code
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [canonL, wcode_tensor, wcode_canonL code (b :: l)]
    simp

/-- An `if` with a true condition is its first branch. -/
alias ite_of := SymPlGH.Shared.ite_of

/-- An `if` with a false condition is its second branch. -/
alias ite_of_not := SymPlGH.Shared.ite_of_not

/-- A dependent `if` with a true condition is its first branch. -/
theorem dite_of {α : Sort*} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬p → α) :
    dite p a b = a h := by
  simp [h]

/-- A dependent `if` with a false condition is its second branch. -/
theorem dite_of_not {α : Sort*} {p : Prop} [Decidable p] (h : ¬p) (a : p → α) (b : ¬p → α) :
    dite p a b = b h := by
  simp [h]

/-- One step of the reading of postfix word tokens: `0` the empty word, `1` the product of the
last two words, `c + 2` the letter `c`. -/
def wstep : Option (List (Word ℕ)) → ℕ → Option (List (Word ℕ))
  | some st, 0 => some (.empty :: st)
  | some (v :: u :: st), 1 => some (.tensor u v :: st)
  | some st, c + 2 => some (.letter c :: st)
  | _, _ => none

/-- The word of a token list. -/
def decW (l : List ℕ) : Word ℕ :=
  match l.foldl wstep (some []) with
  | some [w] => w
  | _ => .empty

/-- The tokens of a word. -/
def encW : Word ℕ → List ℕ
  | .empty => [0]
  | .letter c => [c + 2]
  | .tensor U V => encW U ++ encW V ++ [1]

/-- Running the word step on the encoding of a word pushes the word. -/
theorem foldl_encW : ∀ (W : Word ℕ) (st : List (Word ℕ)),
    (encW W).foldl wstep (some st) = some (W :: st)
  | .empty, _ => rfl
  | .letter _, _ => rfl
  | .tensor U V, st => by
    rw [encW, List.foldl_append, List.foldl_append, foldl_encW U, foldl_encW V]; rfl

/-- Decoding the code of a word gives the word back. -/
theorem decW_encW (W : Word ℕ) : decW (encW W) = W := by
  rw [decW, foldl_encW]

/-- The word in the letters `α` of a word in letter numbers, invalid letters read as the empty
word. -/
def wdec {α : Type} (f : ℕ → Option α) : Word ℕ → Word α
  | .empty => .empty
  | .letter c => (f c).elim .empty .letter
  | .tensor U V => .tensor (wdec f U) (wdec f V)

/-- The word of a leaf: `none` the empty word. -/
def leafO {α : Type} (x : Option α) : Word α := x.elim .empty .letter

/-- **The right-nested word on a list of leaves**, `none` an empty leaf. -/
def rnest {α : Type} : List (Option α) → Word α
  | [] => .empty
  | [x] => leafO x
  | x :: y :: l => .tensor (leafO x) (rnest (y :: l))

/-- The right-nested word of `x :: l`, for nonempty `l`, is the leaf of `x` tensored with the
    right-nested word of `l`. -/
theorem rnest_cons {α : Type} (x : Option α) {l : List (Option α)} (hl : l ≠ []) :
    rnest (x :: l) = .tensor (leafO x) (rnest l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y l => rfl

namespace Shape

variable (s : Shape)

/-- Dimensions of the general letters. -/
def dims : List ℕ := s.1
/-- Number of symmetric letters. -/
def nsym : ℕ := s.2.1
/-- The matrices: rows, columns, constant entries. -/
def mats : List (ℕ × ℕ × Option (List (List NumC))) := s.2.2.1
/-- Swaps: `swaps[a][b]` is the index of `D_a D_b → D_b D_a`. -/
def swaps : List (List ℕ) := s.2.2.2.1
/-- Passages: `remPass[a][l]` is the index of `D_a R_l → R_l D_a`. -/
def remPass : List (List ℕ) := s.2.2.2.2.1
/-- The maps `b : R_i B → R_j`. -/
def bmaps : List (ℕ × ℕ × List ℕ × ℕ) := s.2.2.2.2.2.1
/-- The blocks of `e_{il}`: `eblocks[i][l]` lists `(k, V, index)`. -/
def eblocks : List (List (List (ℕ × List ℕ × ℕ))) := s.2.2.2.2.2.2.1
/-- The symmetric generators. -/
def symGens : List (List ℕ × List ℕ × ℕ) := s.2.2.2.2.2.2.2.1
/-- The generators of the whole category. -/
def catGens : List (List ℕ × List ℕ × ℕ) := s.2.2.2.2.2.2.2.2.1
/-- The listed diagrams of the queries. -/
def queries : List (List ℕ × List ℕ × List (List ℕ)) := s.2.2.2.2.2.2.2.2.2.1
/-- Further identities. -/
def extra : List (List MTok × List MTok) := s.2.2.2.2.2.2.2.2.2.2.1
/-- The dimension of the reference. -/
def kdim : ℕ := s.2.2.2.2.2.2.2.2.2.2.2.1
/-- The indices of the left actions: `actL[c][i]` for the code `c` and the basis element `i`. -/
def actL : List (List ℕ) := s.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- The indices of the right actions. -/
def actR : List (List ℕ) := s.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The dimension of a general letter. -/
def dim (g : ℕ) : ℕ := s.dims.getD g 0
/-- The size of a letter code: `k` for the unit code `0`. -/
def cdim (c : ℕ) : ℕ := if c = 0 then s.kdim else s.dim (c - 1)
/-- The number of remainders. -/
def nrem : ℕ := s.dims.length - s.nsym
/-- The largest letter code of the shape: the symmetric letters have the codes `1, …, nsym` and the
remainders the codes `nsym + 1, …, dims.length`. -/
def ncode : ℕ := max s.dims.length s.nsym
/-- A code list of the shape: every code is the code `0` of the reference or the code of a letter. -/
def Inner (l : List ℕ) : Prop := ∀ c ∈ l, c ≤ s.ncode
/-- The sizes of a matrix of the list. -/
def rows (k : ℕ) : ℕ := (s.mats.getD k (0, 0, none)).1
/-- The column count of the `k`-th matrix slot of a shape. -/
def cols (k : ℕ) : ℕ := (s.mats.getD k (0, 0, none)).2.1
/-- The swap index. -/
def swapIdx (a b : ℕ) : ℕ := (s.swaps.getD a []).getD b 0
/-- The passage index. -/
def passIdx (a l : ℕ) : ℕ := (s.remPass.getD a []).getD l 0
/-- The index of the left action of the basis element `i` on the code `c`. -/
def actLIdx (c i : ℕ) : ℕ := (s.actL.getD c []).getD i 0
/-- The index of the right action of the basis element `i` on the code `c`. -/
def actRIdx (c i : ℕ) : ℕ := (s.actR.getD c []).getD i 0
/-- The blocks of `e_{il}` (remainder code `i`, remainder `l`). -/
def eblk (i l : ℕ) : List (ℕ × List ℕ × ℕ) := (s.eblocks.getD i []).getD l []
/-- The swaps as symmetric generators. -/
def swapGens : List (List ℕ × List ℕ × ℕ) :=
  (List.range s.nsym).flatMap fun a => (List.range s.nsym).map fun b =>
    (encW (.tensor (.letter a) (.letter b)), encW (.tensor (.letter b) (.letter a)), s.swapIdx a b)
/-- All symmetric generators: the listed ones and the swaps. -/
def allSym : List (List ℕ × List ℕ × ℕ) := s.symGens ++ s.swapGens

/-- The symmetric letters. -/
abbrev Sym := Fin s.nsym
/-- The remainders. -/
abbrev Rem := Fin s.nrem

/-- The code of a remainder index (`0` for `R₀`). -/
def ocode : Option s.Rem → ℕ
  | none => 0
  | some l => l.val + 1

/-- The remainder index of a code. -/
def odec (k : ℕ) : Option s.Rem :=
  if k = 0 then none else if h : k - 1 < s.nrem then some ⟨k - 1, h⟩ else none

/-- The general letter of a symmetric letter or a remainder. -/
def gidx : s.Sym ⊕ s.Rem → ℕ
  | .inl a => a.val
  | .inr l => s.nsym + l.val

/-- The symmetric letter of a letter index. -/
def decS (a : ℕ) : Option s.Sym := if h : a < s.nsym then some ⟨a, h⟩ else none

/-- The general letter of a letter index. -/
def decG (a : ℕ) : Option (s.Sym ⊕ s.Rem) :=
  if h : a < s.nsym then some (.inl ⟨a, h⟩)
  else if h' : a - s.nsym < s.nrem then some (.inr ⟨a - s.nsym, h'⟩) else none

/-- The symmetric word of a token list. -/
def canonS (l : List ℕ) : Word s.Sym := wdec s.decS (decW l)

/-- The leaf of a flat code: `0` the empty word, `c + 1` the general letter `c`. -/
def decG0 (c : ℕ) : Option (s.Sym ⊕ s.Rem) := if c = 0 then none else s.decG (c - 1)

/-- The right-nested general word of a flat code list. -/
def canonG (l : List ℕ) : Word (s.Sym ⊕ s.Rem) := rnest (l.map s.decG0)

/-- The flat matrix of entry `k` of the list, restricted to its box. -/
def mat (A : ℕ → FM) (k : ℕ) : FM := fbox (s.rows k) (s.cols k) (A k)

/-- The flat code of a remainder index: `0` for `R₀`. -/
def rcode : Option s.Rem → ℕ
  | none => 0
  | some l => s.nsym + l.val + 1

/-- The codes of a listed map are remainder codes. -/
def bok (b : ℕ × ℕ × List ℕ × ℕ) : Bool := decide (b.1 ≤ s.nrem) && decide (b.2.1 ≤ s.nrem)

variable {s}

/-- Every listed letter code is at most the number of codes. -/
theorem le_ncode {c : ℕ} (h : c ≤ s.dims.length) : c ≤ s.ncode := le_max_of_le_left h

/-- Every remainder code is at most the number of codes. -/
theorem rcode_le (i : Option s.Rem) : s.rcode i ≤ s.ncode := by
  rcases i with _ | l
  · exact Nat.zero_le _
  · have := l.isLt
    simp only [rcode, ncode, nrem] at this ⊢
    omega

/-- Every symmetric letter code is at most the number of codes. -/
theorem sym_le (a : s.Sym) : a.val + 1 ≤ s.ncode := by
  have := a.isLt
  simp only [ncode]
  omega

/-- Every remainder letter code is at most the number of codes. -/
theorem rem_le (l : s.Rem) : s.nsym + l.val + 1 ≤ s.ncode := by
  have := l.isLt
  simp only [ncode, nrem] at this ⊢
  omega

/-- The empty code list is inner. -/
theorem inner_nil : s.Inner [] := fun _ h => absurd h List.not_mem_nil

/-- The list `c :: l` is inner exactly when `c` is a code and `l` is inner. -/
theorem inner_cons {c : ℕ} {l : List ℕ} : s.Inner (c :: l) ↔ c ≤ s.ncode ∧ s.Inner l := by
  simp [Inner]

/-- A concatenation is inner exactly when both parts are. -/
theorem inner_append {l l' : List ℕ} : s.Inner (l ++ l') ↔ s.Inner l ∧ s.Inner l' := by
  simp only [Inner, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- A one-element list is inner exactly when its entry is a code. -/
theorem inner_singleton {c : ℕ} : s.Inner [c] ↔ c ≤ s.ncode := by simp [Inner]

/-- The list `[0]` is inner. -/
theorem inner_zero : s.Inner [0] := inner_singleton.2 (Nat.zero_le _)

/-- If all letters have codes within range, the code list of every word is inner. -/
theorem inner_wcode {α : Type} {code : α → ℕ} (h : ∀ a, code a ≤ s.ncode) :
    ∀ W : Word α, s.Inner (wcode code W)
  | .empty => inner_zero
  | .letter a => inner_singleton.2 (h a)
  | .tensor U V => inner_append.2 ⟨inner_wcode h U, inner_wcode h V⟩

end Shape

/-- **A model of a shape** at the flat matrices `A`: a monoidal dagger category with a flat
reading and letters whose sizes, actions of the reference and balancing projections are those
listed by the shape (Section 43). The sizes and the actions are fixed at the reference and
the letters of the shape (the codes `c ≤ s.ncode`); further codes may carry further letters, such as the
letters outside the shape of a grading part (Section 44). -/
structure Model (s : Shape) (A : ℕ → FM) where
  /-- The category. -/
  C : Type
  [cat : Category.{0} C]
  [mon : MonoidalCategory C]
  [preadd : Preadditive C]
  [lin : Linear ℂ C]
  [mpre : MonoidalPreadditive C]
  [mlin : MonoidalLinear ℂ C]
  /-- Its adjoint. -/
  d : MonoidalDagger C
  /-- Its flat reading. -/
  r : FlatCat d
  /-- The letters, by code (`c ≥ 1`). -/
  Lt : ℕ → C
  ol_Lt : ∀ c, c ≠ 0 → r.ol (Lt c) = [c]
  u_eq : r.u = 0
  dim_eq : ∀ c ≤ s.ncode, r.dim c = s.cdim c
  lact_one : ∀ c ≤ s.ncode, ∀ i < s.kdim,
    r.lact [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i))
  ract_one : ∀ c ≤ s.ncode, ∀ i < s.kdim,
    r.ract [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c i))
  lact_cons : ∀ c (l : List ℕ), l ≠ [] → ∀ i, r.lact (c :: l) i =
    fkron (r.dim c) (r.dim c) (szL r.dim l) (szL r.dim l) (r.lact [c] i) (fid (szL r.dim l))
  ract_cons : ∀ c (l : List ℕ), l ≠ [] → ∀ i, r.ract (c :: l) i =
    fkron (r.dim c) (r.dim c) (szL r.dim l) (szL r.dim l) (fid (r.dim c)) (r.ract l i)
  fProgram_single : ∀ c, r.fP [c] = fid (r.dim c)
  fProgram_cons : ∀ c (l : List ℕ), l ≠ [] → r.fP (c :: l) =
    ∑ i ∈ Finset.range s.kdim, fkron (r.dim c) (r.dim c) (szL r.dim l) (szL r.dim l)
      (fmul (r.dim c) (r.dim c) (r.dim c) (r.ract [c] i) (fid (r.dim c)))
      (fmul (szL r.dim l) (szL r.dim l) (szL r.dim l) (r.lact l i) (r.fP l))

attribute [instance] Model.cat Model.mon Model.preadd Model.lin Model.mpre Model.mlin

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

/-- The map with a given flat matrix, when it is a reading. -/
def ofR {X Y : M.C} (F : FM) : X ⟶ Y :=
  open Classical in if h : ∃ f : X ⟶ Y, M.r.read f = F then h.choose else 0

/-- If some map reads as `F`, the chosen map `ofR F` reads as `F`. -/
theorem read_ofR {X Y : M.C} {F : FM} (h : ∃ f : X ⟶ Y, M.r.read f = F) :
    M.r.read (M.ofR F : X ⟶ Y) = F := by
  simp only [ofR, h, dite_true]
  generalize_proofs hp
  exact hp.choose_spec

/-- The reference has the dimension of the basis. -/
theorem dim_zero : M.r.dim 0 = s.kdim := by
  rw [M.dim_eq 0 (Nat.zero_le _)]; simp [Shape.cdim]

/-- The size of a code list of the shape. -/
theorem szL_inner {l : List ℕ} (hl : s.Inner l) : szL M.r.dim l = szL s.cdim l := by
  unfold szL
  congr 1
  exact List.map_congr_left fun c hc => M.dim_eq c (hl c hc)

/-- **A model with the sizes and actions of the shape at every code**: the codes beyond the letters of the
shape have size `0`. The model read from the action slots is full (`Shape.slotModel_full`). -/
structure Full : Prop where
  dim : ∀ c, M.r.dim c = s.cdim c
  lact : ∀ c, ∀ i < s.kdim, M.r.lact [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i))
  ract : ∀ c, ∀ i < s.kdim, M.r.ract [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c i))

/-- The letter `D_a`. -/
def D (a : s.Sym) : M.C := M.Lt (a.val + 1)
/-- The remainder `R_l`. -/
def R (l : s.Rem) : M.C := M.Lt (s.nsym + l.val + 1)

/-- **Data of the word lemma** in a model: passages, maps `b`, decompositions, symmetric generators
and generators of the whole category (Lemma 43.2). -/
structure WData where
  P : LetterPassages s.Rem s.Sym M.R M.D
  bs : RemainderMaps s.Rem s.Sym M.R M.D
  E : Decompositions s.Rem s.Sym M.R M.D
  gens : ∀ U V : Word s.Sym, Set (real M.D U ⟶ real M.D V)
  G : ∀ X Y : Word (s.Sym ⊕ s.Rem), Set (real (gl M.R M.D) X ⟶ real (gl M.R M.D) Y)

variable {M}

/-- The symmetric maps of data: generated by its symmetric generators. -/
def WData.sym (Dt : M.WData) : SymmetricSpaces M.D M.d := genSpaces M.d Dt.gens

/-- **Data read from the shape**: every datum is the map with the listed matrix between the words
listed for it. -/
structure WData.Matches (Dt : M.WData) : Prop where
  swap : ∀ a b, M.r.read (Dt.P.swap a b) = s.mat A (s.swapIdx a b)
  remPass : ∀ a l, M.r.read (Dt.P.remPass a l) = s.mat A (s.passIdx a l)
  bs_to : ∀ {i j : Option s.Rem} (x : Dt.bs.idx i j), ∃ b ∈ s.bmaps, b.1 = s.ocode i ∧
    b.2.1 = s.ocode j ∧ Dt.bs.word x = s.canonS b.2.2.1 ∧ M.r.read (Dt.bs.map x) = s.mat A b.2.2.2
  bs_from : ∀ b ∈ s.bmaps, ∀ (i j : Option s.Rem), b.1 = s.ocode i → b.2.1 = s.ocode j →
    ∃ x : Dt.bs.idx i j, Dt.bs.word x = s.canonS b.2.2.1 ∧ M.r.read (Dt.bs.map x) = s.mat A b.2.2.2
  blocks : ∀ i l, List.Forall₂ (fun x e => x.1 = s.odec e.1 ∧ x.2.1 = s.canonS e.2.1 ∧
    M.r.read x.2.2 = s.mat A e.2.2) (Dt.E.blocks i l) (s.eblk (s.ocode i) l.val)
  gens : ∀ (U V : Word s.Sym) (f : real M.D U ⟶ real M.D V), f ∈ Dt.gens U V ↔
    ∃ e ∈ s.allSym, U = s.canonS e.1 ∧ V = s.canonS e.2.1 ∧ M.r.read f = s.mat A e.2.2
  G : ∀ (X Y : Word (s.Sym ⊕ s.Rem)) (f : real (gl M.R M.D) X ⟶ real (gl M.R M.D) Y), f ∈ Dt.G X Y ↔
    ∃ e ∈ s.catGens, X = s.canonG e.1 ∧ Y = s.canonG e.2.1 ∧ M.r.read f = s.mat A e.2.2

end Model

end SymPlGH.Decision.Compile.Bal
