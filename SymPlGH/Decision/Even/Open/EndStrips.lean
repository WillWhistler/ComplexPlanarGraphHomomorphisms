module

public import SymPlGH.Decision.Even.Open.EndTrees
public import SymPlGH.Decision.Even.GenPlane

/-!
# Strips and decoders of the end trees as layout pieces

Section 14 and Theorem 42.1, continued. A strip through a word is a chain of strip pieces, one for each letter,
the first letter innermost: the strip through `x :: W` is the strip through `W` around the strip through `x`
(`val_strip_cons`, `word_strip_cons`), and a strip through one table letter is its strip piece (`treeReads_strip1`). A
decoder of the shore `L` is its decoder piece with the old letters of its word (`treeReads_decoder`). With the COPY
pieces, every good tree of the strand `A_L` without marks is read by a tree of layout pieces (`exists_treeReads`), for
the kit `pieceKit lay R pass dec` whenever the strip and decoder pieces read `pass` and `dec` (`StripLaw`, `DecLaw`).
The piece roles give them for the conjugate passage blocks and decoder columns of the roles (`stripLaw_of_pcLaws`,
`decLaw_of_pcLaws`): the interval test reads the adjoint of the row of a tree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-! ### Values of strips -/

section Values

variable (K : StrandKit)

/-- Summing the passage against the indicator of `p` gives the passage at `p`. -/
theorem sum_pass_delta (x : Letter) {p : ℕ} (hp : p < K.q) (i a' a : ℕ) :
    ∑ k : Fin K.q, K.pass x k.val i a' a * (if p = k.val then (1 : ℂ) else 0) = K.pass x p i a' a := by
  rw [Fintype.sum_eq_single ⟨p, hp⟩]
  · simp
  · intro k hk
    have : p ≠ k.val := fun e => hk (Fin.ext e.symm)
    simp [this]

/-- The word block of a one-letter word is the passage of the letter. -/
theorem wordBlock_one (x : Letter) {p : ℕ} (hp : p < K.q) (i a' a : ℕ) :
    wordBlock K.q K.pass [x] p i [a'] [a] = K.pass x p i a' a :=
  sum_pass_delta K x hp i a' a

/-- **The strip through the empty word** is its child. -/
theorem val_strip_nil (c : StrandTree) {p : ℕ} (hp : p < K.q) (m : ℕ) (l : List ℕ)
    (hl : l.length = (c.word K).length) : (StrandTree.strip [] c).val K p m l = c.val K p m l := by
  show ∑ i : Fin K.q, wordBlock K.q K.pass [] p i.val (l.take 0).reverse (l.drop (0 + (c.word K).length)) *
    c.val K i.val m ((l.drop 0).take (c.word K).length) = _
  rw [Nat.zero_add, ← hl, List.drop_length, List.drop_zero, List.take_length, List.take_zero, List.reverse_nil]
  rw [Fintype.sum_eq_single ⟨p, hp⟩]
  · show (if p = p then (1 : ℂ) else 0) * _ = _
    simp
  · intro i hi
    have : p ≠ i.val := fun e => hi (Fin.ext e.symm)
    show (if p = i.val then (1 : ℂ) else 0) * _ = 0
    simp [this]

/-- **The strip through one letter** at an assignment of its contour word. -/
theorem val_strip_one (x : Letter) (c : StrandTree) {p : ℕ} (hp : p < K.q) (m a' a : ℕ) (v : List ℕ)
    (hv : v.length = (c.word K).length) :
    (StrandTree.strip [x] c).val K p m (a' :: (v ++ [a])) =
      ∑ i : Fin K.q, K.pass x p i.val a' a * c.val K i.val m v := by
  have e2 : (a' :: (v ++ [a])).drop ([x].length + (c.word K).length) = [a] := by
    rw [List.length_singleton, Nat.add_comm, ← hv]
    exact List.drop_left
  have e3 : ((a' :: (v ++ [a])).drop [x].length).take (c.word K).length = v := by
    rw [← hv]
    exact List.take_left
  show ∑ i : Fin K.q, wordBlock K.q K.pass [x] p i.val ((a' :: (v ++ [a])).take [x].length).reverse
      ((a' :: (v ++ [a])).drop ([x].length + (c.word K).length)) *
    c.val K i.val m (((a' :: (v ++ [a])).drop [x].length).take (c.word K).length) = _
  rw [e2, e3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((a' :: (v ++ [a])).take [x].length).reverse = [a'] from rfl, wordBlock_one K x hp]

/-- A strip through the empty word does not change the word of a tree. -/
theorem word_strip_nil (c : StrandTree) : c.word K = (StrandTree.strip [] c).word K := by
  show c.word K = WordNode.dualWord [] ++ (c.word K ++ [])
  rw [List.append_nil]
  rfl

/-- Stripping through a word after one letter is stripping through the longer word. -/
theorem word_strip_cons (x : Letter) (W : Word) (c : StrandTree) :
    (StrandTree.strip W (.strip [x] c)).word K = (StrandTree.strip (x :: W) c).word K := by
  show WordNode.dualWord W ++ ((WordNode.dualWord [x] ++ (c.word K ++ [x])) ++ W) =
    WordNode.dualWord (x :: W) ++ (c.word K ++ x :: W)
  rw [show x :: W = [x] ++ W from rfl, WordNode.dualWord_append]
  simp only [List.append_assoc]

/-- **A strip through `x :: W` is the strip through `W` around the strip through `x`**, at an assignment of the
contour word. -/
theorem val_strip_cons (x : Letter) (W : Word) (c : StrandTree) (p m a' a : ℕ)
    (u v z : List ℕ) (hu : u.length = W.length) (hv : v.length = (c.word K).length) :
    (StrandTree.strip W (.strip [x] c)).val K p m (u ++ ((a' :: (v ++ [a])) ++ z)) =
      (StrandTree.strip (x :: W) c).val K p m (u ++ ((a' :: (v ++ [a])) ++ z)) := by
  have hY : ((StrandTree.strip [x] c).word K).length = (a' :: (v ++ [a])).length := by
    show (WordNode.dualWord [x] ++ (c.word K ++ [x])).length = _
    simp [WordNode.dualWord, hv]
  have hA1 : (u ++ ((a' :: (v ++ [a])) ++ z)).take W.length = u := by
    rw [← hu]
    exact List.take_left
  have hA2 : (u ++ ((a' :: (v ++ [a])) ++ z)).drop (W.length + ((StrandTree.strip [x] c).word K).length) = z := by
    rw [hY, ← hu, List.drop_length_add_append]
    exact List.drop_left
  have hA3 : ((u ++ ((a' :: (v ++ [a])) ++ z)).drop W.length).take ((StrandTree.strip [x] c).word K).length =
      a' :: (v ++ [a]) := by
    rw [hY, ← hu, List.drop_left]
    exact List.take_left
  have hB1 : ((u ++ ((a' :: (v ++ [a])) ++ z)).take (x :: W).length).reverse = a' :: u.reverse := by
    rw [List.length_cons, ← hu, List.take_length_add_append]
    show (u ++ [a']).reverse = a' :: u.reverse
    rw [List.reverse_append]
    rfl
  have hB2 : (u ++ ((a' :: (v ++ [a])) ++ z)).drop ((x :: W).length + (c.word K).length) = a :: z := by
    rw [List.length_cons, ← hu, ← hv, Nat.add_assoc, List.drop_length_add_append, Nat.add_comm 1,
      List.cons_append, List.drop_succ_cons, List.append_assoc, List.drop_left]
    rfl
  have hB3 : ((u ++ ((a' :: (v ++ [a])) ++ z)).drop (x :: W).length).take (c.word K).length = v := by
    rw [List.length_cons, ← hu, ← hv, List.drop_length_add_append]
    show List.take v.length ((v ++ [a]) ++ z) = v
    rw [List.append_assoc]
    exact List.take_left
  show ∑ k : Fin K.q, wordBlock K.q K.pass W p k.val ((u ++ ((a' :: (v ++ [a])) ++ z)).take W.length).reverse
      ((u ++ ((a' :: (v ++ [a])) ++ z)).drop (W.length + ((StrandTree.strip [x] c).word K).length)) *
      (StrandTree.strip [x] c).val K k.val m
        (((u ++ ((a' :: (v ++ [a])) ++ z)).drop W.length).take ((StrandTree.strip [x] c).word K).length) =
    ∑ i : Fin K.q, wordBlock K.q K.pass (x :: W) p i.val ((u ++ ((a' :: (v ++ [a])) ++ z)).take (x :: W).length).reverse
      ((u ++ ((a' :: (v ++ [a])) ++ z)).drop ((x :: W).length + (c.word K).length)) *
      c.val K i.val m (((u ++ ((a' :: (v ++ [a])) ++ z)).drop (x :: W).length).take (c.word K).length)
  rw [hA1, hA2, hA3, hB1, hB2, hB3]
  calc _ = ∑ k : Fin K.q, ∑ i : Fin K.q,
        K.pass x k.val i.val a' a * wordBlock K.q K.pass W p k.val u.reverse z * c.val K i.val m v := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [val_strip_one K x c k.isLt m a' a v hv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i : Fin K.q, ∑ k : Fin K.q,
        K.pass x k.val i.val a' a * wordBlock K.q K.pass W p k.val u.reverse z * c.val K i.val m v :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show _ = (∑ k : Fin K.q, K.pass x k.val i.val a' a * wordBlock K.q K.pass W p k.val u.reverse z) *
          c.val K i.val m v
        rw [Finset.sum_mul]

end Values

/-! ### Assignments of strip words -/

/-- A valid index of a one-letter strip word splits into an index of the letter, of the inner word
    and of the letter. -/
theorem valid_strip_one {dim : ℕ → ℕ} {x : Letter} {w : Word} {o : List ℕ}
    (h : Valid dim ((x.1, !x.2) :: (w ++ [x])) o) :
    ∃ a' v a, o = a' :: (v ++ [a]) ∧ a' < dim x.1 ∧ Valid dim w v ∧ a < dim x.1 := by
  obtain ⟨a', o', rfl, ha', h'⟩ : ∃ a' o', o = a' :: o' ∧ a' < dim x.1 ∧ Valid dim (w ++ [x]) o' := by
    cases h with
    | cons ha h' => exact ⟨_, _, rfl, ha, h'⟩
  have h1 := Valid.take_append h'
  have h2 := Valid.drop_append h'
  obtain ⟨a, ha, hd⟩ : ∃ a, a < dim x.1 ∧ o'.drop w.length = [a] := by
    generalize hd : o'.drop w.length = d at h2
    cases h2 with
    | cons ha hn =>
      cases hn
      exact ⟨_, ha, rfl⟩
  refine ⟨a', o'.take w.length, a, ?_, ha', h1, ha⟩
  rw [← hd, List.take_append_drop]

/-- **The row-major number is the flat index** of the dimensions of a word. -/
theorem flatOf_dimsOf (dim : ℕ → ℕ) : ∀ (W : Word) (o : List ℕ),
    Cert.flatOf (Cert.dimsOf dim W) o = wordNum dim W o
  | [], o => by cases o <;> rfl
  | _ :: _, [] => rfl
  | a :: W, i :: o => by
    show i * (Cert.dimsOf dim W).prod + Cert.flatOf (Cert.dimsOf dim W) o = i * wordSize dim W + wordNum dim W o
    rw [flatOf_dimsOf dim W o]
    rfl

/-! ### Fills of old letters -/

section Olds

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {h : EvenFlat M.r M.R M.D} {hP : Dt.P.Unitary M.d} {hE : Dt.E.Isometric M.d}
  {R : Cert.EvenRoles} {ow : Letter → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)}

variable (M Dt h hP hE) in
/-- The slots of a list of old letters. -/
def oldSlots : List (evenAug s lay).Rem →
    List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)
  | [] => []
  | o :: os => .inr o :: oldSlots os

/-- The old slots of a list of remainders are the remainders. -/
theorem oldSlots_map : ∀ os : List (evenAug s lay).Rem, oldSlots M Dt h hP hE os = os.map Sum.inr
  | [] => rfl
  | o :: os => congrArg
      (List.cons (Sum.inr o : (Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old))
      (oldSlots_map os)

variable (M Dt h hP hE) in
/-- The fill of a list of old letters. -/
def oldsFill : (os : List (evenAug s lay).Rem) → PieceFill (Cert.alphaOf M Dt h hP hE lay) (oldSlots M Dt h hP hE os)
  | [] => .nil
  | o :: os => (PieceFill.old (A := Cert.alphaOf M Dt h hP hE lay) o (oldsFill os) : _)

/-- The value of a fill of `n` old letters: the indicator of the colours of the slots being the assignment. -/
def oldsV : ℕ → List ℕ → List ℕ → ℂ
  | 0, _, _ => 1
  | n + 1, cs, l => (if cs.headD 0 = l.headD 0 then 1 else 0) * oldsV n cs.tail l.tail

/-- Under the layout conditions, the slot numbering of a remainder has its listed dimension. -/
theorem slotN_rem (hok : Cert.LayOK s lay) (o : (evenAug s lay).Rem) :
    ((Cert.numOf M Dt h hP hE lay).slot (.inr o)).n = s.dim o.val :=
  Cert.on_n M Dt h hP hE hok o

/-- The size of the signature of old slots matching a word is its word size. -/
theorem sigN_olds (hok : Cert.LayOK s lay) : ∀ {os : List (evenAug s lay).Rem} {w : Word},
    List.Forall₂ (fun o a => s.dim o.val = R.dim a.1) os w →
    ((Cert.numOf M Dt h hP hE lay).sig (oldSlots M Dt h hP hE os)).n = wordSize R.dim w
  | [], [], _ => rfl
  | o :: os, a :: w, .cons hd hr => by
    show ((Cert.numOf M Dt h hP hE lay).slot (.inr o)).n *
      ((Cert.numOf M Dt h hP hE lay).sig (oldSlots M Dt h hP hE os)).n = _
    rw [slotN_rem hok, hd, sigN_olds hok hr, wordSize_cons]

variable (ht : Cert.TrivFlat M.r) (hok : Cert.LayOK s lay)

include ht hok in
/-- **A fill of old letters** reads the word of their table letters with the indicator value. -/
theorem fillReads_olds {os : List (evenAug s lay).Rem} {w : Word}
    (hr : List.Forall₂ (fun o a => ow a = wordRem s lay o ∧ s.dim o.val = R.dim a.1) os w) :
    FillReads M Dt h hP hE R ow (oldsFill M Dt h hP hE os) w (oldsV os.length) := by
  induction hr with
  | nil => exact fillReads_nil ht
  | cons hoa _ ih => exact fillReads_old ht hok _ _ hoa.1 hoa.2 ih

include hok in
/-- **The sum over the colours of a fill of old letters** with the indicator value picks the row-major number of the
assignment. -/
theorem sum_olds : ∀ {os : List (evenAug s lay).Rem} {w : Word},
    List.Forall₂ (fun o a => s.dim o.val = R.dim a.1) os w → ∀ (F : ℕ → ℂ) (o : List ℕ), Valid R.dim w o →
    ∑ c : (Cert.alphaOf M Dt h hP hE lay).SigCol (oldSlots M Dt h hP hE os),
      F (((Cert.numOf M Dt h hP hE lay).sig (oldSlots M Dt h hP hE os)).idx c) *
        oldsV os.length (slotCols M Dt h hP hE (oldSlots M Dt h hP hE os) c) o = F (wordNum R.dim w o)
  | [], [], _, F, o, ho => by
    cases ho
    show ∑ c : (Cert.alphaOf M Dt h hP hE lay).SigCol [],
      F (((Cert.numOf M Dt h hP hE lay).sig []).idx c) * oldsV 0 (slotCols M Dt h hP hE [] c) [] = F 0
    rw [sum_sigCol_nil, sigIdx_unit]
    exact mul_one _
  | o₁ :: os, a :: w, .cons hd hr, F, o, ho => by
    obtain ⟨i, o', rfl, hi, ho'⟩ : ∃ i o', o = i :: o' ∧ i < R.dim a.1 ∧ Valid R.dim w o' := by
      cases ho with
      | cons hi ho' => exact ⟨_, _, rfl, hi, ho'⟩
    have hiN : i < ((Cert.numOf M Dt h hP hE lay).slot (.inr o₁)).n := by
      rw [slotN_rem hok, hd]; exact hi
    show ∑ c : (Cert.alphaOf M Dt h hP hE lay).SigCol (.inr o₁ :: oldSlots M Dt h hP hE os),
      F (((Cert.numOf M Dt h hP hE lay).sig (.inr o₁ :: oldSlots M Dt h hP hE os)).idx c) *
        oldsV (os.length + 1) (slotCols M Dt h hP hE (.inr o₁ :: oldSlots M Dt h hP hE os) c) (i :: o') =
      F (i * wordSize R.dim w + wordNum R.dim w o')
    rw [sum_sigCol_cons]
    simp only [sigIdx_cons, slotCols, oldsV, List.headD_cons, List.tail_cons]
    rw [sum_single_idx _ hiN]
    · simp only [num_idx_symm, ↓reduceIte, one_mul]
      rw [sum_olds hr (fun z => F (i * ((Cert.numOf M Dt h hP hE lay).sig (oldSlots M Dt h hP hE os)).n + z))
        o' ho', sigN_olds hok hr]
    · intro x hx
      simp [hx]

end Olds

/-! ### The laws of the strip and decoder pieces -/

/-- **The strip pieces of the strand of the shore `sh` read the passage blocks `pass`**: the strip piece of the
oriented table letter `(x, b)` has the entry `pass (x, b) p l a c` at the parent colour `p`, the slots `a` (the dual
letter), `l` (the child) and `c` (the letter). -/
def StripLaw (s : Shape) (lay : EvenLayout) (A : ℕ → FM) (R : Cert.EvenRoles) (Q : Cert.PRoles) (sh : Bool)
    (pass : Blocks ℂ) : Prop :=
  ∀ i < lay.pieces.length, ∀ x b, Q.tag i = (2, sh, x, b) →
    ∀ a < R.dim x, ∀ l < lay.P, ∀ c < R.dim x, ∀ p < lay.P,
      Cert.pcT s lay A i (a * lay.P * R.dim x + l * R.dim x + c) p = pass (x, b) p l a c

/-- **The decoder pieces of the strand of the shore `sh` read the decoder entries `dec`**: the piece of the decoder
`d` has the entry `dec d p o` at the parent colour `p` and the row-major number of an assignment `o` of the word
of `d`. -/
def DecLaw (s : Shape) (lay : EvenLayout) (A : ℕ → FM) (R : Cert.EvenRoles) (Q : Cert.PRoles) (sh : Bool)
    (dec : ℕ → ℕ → List ℕ → ℂ) : Prop :=
  ∀ i < lay.pieces.length, ∀ d, Q.tag i = (3, sh, d, false) → ∀ p < lay.P, ∀ o,
    Valid R.dim (R.decoders.getD d default).2.2.1 o →
      Cert.pcT s lay A i (wordNum R.dim (R.decoders.getD d default).2.2.1 o) p = dec d p o

/-- The strip pieces of the piece roles read the conjugate passage blocks of the roles. -/
theorem stripLaw_of_pcLaws {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : Cert.EvenRoles} {Q : Cert.PRoles}
    (hpc : Cert.PcLaws s lay R Q A) (sh : Bool) :
    StripLaw s lay A R Q sh (fun x p l a c => star (Cert.passR s lay A R sh x p l a c)) := by
  intro i hi x b ht
  have := (hpc.strip i hi (by rw [ht])).2
  simp only [ht] at this
  exact this

/-- The decoder pieces of the piece roles read the conjugate decoder columns of the roles. -/
theorem decLaw_of_pcLaws {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : Cert.EvenRoles} {Q : Cert.PRoles}
    (hpc : Cert.PcLaws s lay R Q A) (sh : Bool) :
    DecLaw s lay A R Q sh (fun d p o => star ((kitOf s lay A R).decEntry sh d p o)) := by
  intro i hi d ht p hp o ho
  obtain ⟨hdl, hsh, hlaw⟩ := hpc.dec i hi (by rw [ht])
  simp only [ht] at hdl hsh hlaw
  have hd : d ∈ decsOf R sh := List.mem_filter.2 ⟨List.mem_range.2 hdl, decide_eq_true hsh⟩
  rw [hlaw _ (wordNum_lt ho) p hp]
  show _ = star ((kitOf s lay A R).decEntry sh d p o)
  rw [decEntry_of_mem hd]
  show _ = star ((evenAug s lay).mat A (R.decoders.getD d default).2.2.2 p
    (Cert.flatOf (Cert.dimsOf R.dim (R.decoders.getD d default).2.2.1) o))
  rw [flatOf_dimsOf]

/-! ### The pieces of strips and decoders -/

section Strips

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {h : EvenFlat M.r M.R M.D} {hP : Dt.P.Unitary M.d} {hE : Dt.E.Isometric M.d}
  {R : Cert.EvenRoles} {hok : Cert.LayOK s lay} {ow : Letter → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)}
  (ht : Cert.TrivFlat M.r) {Q : Cert.PRoles} (hpc : Cert.PcLaws s lay R Q A)
  (hrem : ∀ a : Letter, a.1 < R.letters.length → ∀ o : (evenAug s lay).Rem, o.val = Q.rem a →
    ow a = wordRem s lay o)
  {sh : Bool} {pass : Blocks ℂ} {dec : ℕ → ℕ → List ℕ → ℂ}
  (hstrip : StripLaw s lay A R Q sh pass) (hdec : DecLaw s lay A R Q sh dec)

include hpc hstrip in
/-- **The entries of the strip piece of an oriented table letter**: the passage block `pass` at the parent colour, the
child colour and the colours of the two old slots. -/
theorem strip_entry (π : Fin lay.pieces.length) {x₀ : ℕ} {b : Bool} (hπ : Q.tag π.val = (2, sh, x₀, b))
    {o₁ o₂ : (evenAug s lay).Rem} (hd₁ : s.dim o₁.val = R.dim x₀) (hd₂ : s.dim o₂.val = R.dim x₀)
    (p : (Cert.alphaOf M Dt h hP hE lay).PO (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh)))
    (c₁ : (Cert.alphaOf M Dt h hP hE lay).SlotCol (.inr o₁))
    (c₂ : (Cert.alphaOf M Dt h hP hE lay).SlotCol (.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh)))
    (c₃ : (Cert.alphaOf M Dt h hP hE lay).SlotCol (.inr o₂)) :
    (evenAug s lay).mat A (Cert.pslot (lay.pieces.get π))
        (((Cert.numOf M Dt h hP hE lay).sig [.inr o₁, .inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh), .inr o₂]).idx
          (c₁, (c₂, (c₃, ()))))
        (((Cert.numOf M Dt h hP hE lay).po (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx p) =
      pass (x₀, b)
        (((Cert.numOf M Dt h hP hE lay).po (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx p)
        (((Cert.numOf M Dt h hP hE lay).slot (.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx c₂)
        (((Cert.numOf M Dt h hP hE lay).slot (.inr o₁)).idx c₁)
        (((Cert.numOf M Dt h hP hE lay).slot (.inr o₂)).idx c₃) := by
  have hk : ((Cert.numOf M Dt h hP hE lay).pn (kindOf M Dt h hP hE hok hpc.kindR.1 sh)).n = lay.P := kindOf_n Q hpc sh
  have b₁ : ((Cert.numOf M Dt h hP hE lay).slot (.inr o₁)).idx c₁ < R.dim x₀ := by
    have := Cert.Num.idx_lt ((Cert.numOf M Dt h hP hE lay).slot (.inr o₁)) c₁
    rwa [slotN_rem hok, hd₁] at this
  have b₃ : ((Cert.numOf M Dt h hP hE lay).slot (.inr o₂)).idx c₃ < R.dim x₀ := by
    have := Cert.Num.idx_lt ((Cert.numOf M Dt h hP hE lay).slot (.inr o₂)) c₃
    rwa [slotN_rem hok, hd₂] at this
  have key := hstrip π.val π.isLt x₀ b hπ _ b₁ _ (slotIdxK_lt hk c₂) _ b₃ _ (poIdxK_lt hk p)
  rw [Cert.pcT, pieces_getD] at key
  rw [← key]
  erw [sigIdx_cons, sigIdx_cons, sigIdx_cons]
  have e : ((Cert.numOf M Dt h hP hE lay).slot (.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).n = lay.P := hk
  rw [sigIdx_unit, sigN_cons, sigN_cons, sigN_nil, e, slotN_rem hok o₂, hd₂]
  congr 1
  ring

include hpc hrem in
/-- The remainders of a word of table letters are the old letters of their remainder codes. -/
theorem forall₂_rems : ∀ {os : List (evenAug s lay).Rem} {w : Word}, (∀ a ∈ w, a.1 < R.letters.length) →
    os.map Fin.val = w.map Q.rem → List.Forall₂ (fun o a => ow a = wordRem s lay o ∧ s.dim o.val = R.dim a.1) os w
  | [], [], _, _ => .nil
  | o :: os, a :: w, hw, he => by
    simp only [List.map_cons, List.cons.injEq] at he
    have ha := hw a List.mem_cons_self
    refine .cons ⟨hrem a ha o he.1, ?_⟩
      (forall₂_rems (fun b hb => hw b (List.mem_cons_of_mem a hb)) he.2)
    rw [he.1]
    exact (hpc.rem a.1 ha a.2).2
  | [], _ :: _, _, he => absurd he.symm (List.cons_ne_nil _ _)
  | _ :: _, [], _, he => absurd he (List.cons_ne_nil _ _)

include ht hpc hrem hstrip in
/-- **A strip through one table letter** is the strip piece of the letter above the tree of its child. -/
theorem treeReads_strip1 {x₀ : ℕ} (b : Bool) (hx : x₀ < R.letters.length) {c : StrandTree}
    {pt : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh))}
    (hc : TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh) (pieceKit lay R pass dec) c pt) :
    ∃ pt', TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh)
        (pieceKit lay R pass dec) (.strip [(x₀, b)] c) pt' := by
  have hk : ((Cert.numOf M Dt h hP hE lay).pn (kindOf M Dt h hP hE hok hpc.kindR.1 sh)).n = lay.P := kindOf_n Q hpc sh
  obtain ⟨π, hπ⟩ := exists_piece hpc (hpc.coverStrip sh x₀ hx b)
  have h2 : (Q.tag π.val).1 = 2 := by rw [hπ]
  obtain ⟨hpar, o₁, o₂, ho₁, ho₂, hsig⟩ := strip_shape M Dt h hP hE hok hpc sh π h2 (by rw [hπ])
  simp only [hπ] at ho₁ ho₂
  have hr₁ : ow (x₀, !b) = wordRem s lay o₁ := hrem _ hx o₁ ho₁
  have hr₂ : ow (x₀, b) = wordRem s lay o₂ := hrem _ hx o₂ ho₂
  have hd₁ : s.dim o₁.val = R.dim x₀ := by rw [ho₁]; exact (hpc.rem x₀ hx (!b)).2
  have hd₂ : s.dim o₂.val = R.dim x₀ := by rw [ho₂]; exact (hpc.rem x₀ hx b).2
  refine treeReads_of_node ht π hsig hpar (fillReads_old ht hok o₁ (x₀, !b) hr₁ hd₁
    (fillReads_child ht hc (fillReads_old ht hok o₂ (x₀, b) hr₂ hd₂ (fillReads_nil ht)))) rfl fun p o ho => ?_
  obtain ⟨a', v, a, rfl, ha', hv, ha⟩ := valid_strip_one (x := (x₀, b)) ho
  have hm : v.length = (c.word (pieceKit lay R pass dec)).length := hv.length_eq.symm
  have hv1 : (v ++ [a]).take (c.word (pieceKit lay R pass dec)).length = v := List.take_left' hm
  have hv2 : (v ++ [a]).drop (c.word (pieceKit lay R pass dec)).length = [a] := List.drop_left' hm
  have hN₁ : a' < ((Cert.numOf M Dt h hP hE lay).slot (.inr o₁)).n := by
    rw [slotN_rem hok, hd₁]; exact ha'
  have hN₃ : a < ((Cert.numOf M Dt h hP hE lay).slot (.inr o₂)).n := by
    rw [slotN_rem hok, hd₂]; exact ha
  rw [val_strip_one (pieceKit lay R pass dec) (x₀, b) c (poIdxK_lt hk p) 0 a' a v hm]
  simp only [sum_sigCol_cons, sum_sigCol_nil, strip_entry hpc hstrip π hπ hd₁ hd₂ p, slotCols, List.headD_cons,
    List.tail_cons, hv1, hv2, mul_one]
  rw [sum_single_idx _ hN₁]
  · simp only [num_idx_symm, ↓reduceIte, one_mul]
    refine Fintype.sum_equiv (finCongr hk) _ _ fun c₂ => ?_
    rw [sum_single_idx _ hN₃]
    · simp only [num_idx_symm, ↓reduceIte, mul_one]
      rfl
    · intro x hx
      simp [hx]
  · intro x hx
    simp [hx]

include ht hpc hrem hstrip in
/-- **A strip through a word of table letters** is the chain of the strip pieces of its letters. -/
theorem treeReads_strip : ∀ (W : Word) (c : StrandTree), (∀ x ∈ W, x.1 < R.letters.length) →
    ∀ {pt : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh))},
    TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh) (pieceKit lay R pass dec) c pt →
    ∃ pt', TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh)
        (pieceKit lay R pass dec) (.strip W c) pt'
  | [], c, _, pt, hc => ⟨pt, hc.congr (word_strip_nil _ c) fun p l hp hl =>
      (val_strip_nil (pieceKit lay R pass dec) c (lt_of_lt_of_eq hp (kindOf_n Q hpc sh)) 0 l
        hl.length_eq.symm).symm⟩
  | (x₀, b) :: W, c, hW, pt, hc => by
    obtain ⟨pt₁, h₁⟩ := treeReads_strip1 ht hpc hrem hstrip b (hW _ List.mem_cons_self) hc
    obtain ⟨pt₂, h₂⟩ := treeReads_strip W (.strip [(x₀, b)] c) (fun y hy => hW y (List.mem_cons_of_mem _ hy)) h₁
    refine ⟨pt₂, h₂.congr (word_strip_cons _ (x₀, b) W c) fun p l hp hl => ?_⟩
    have hl' : Valid R.dim (WordNode.dualWord W ++
        ((StrandTree.strip [(x₀, b)] c).word (pieceKit lay R pass dec) ++ W)) l := hl
    obtain ⟨l₁, y, l₃, rfl, h1, h2, h3⟩ := valid_split_right hl'
    obtain ⟨a', v, a, rfl, -, hv, -⟩ := valid_strip_one (x := (x₀, b)) (w := c.word (pieceKit lay R pass dec)) h2
    have hu : l₁.length = W.length := by
      have := h1.length_eq
      simp only [WordNode.dualWord, List.length_map, List.length_reverse] at this
      exact this.symm
    exact val_strip_cons (pieceKit lay R pass dec) (x₀, b) W c p 0 a' a l₁ v l₃ hu hv.length_eq.symm

include ht hpc hrem hdec in
/-- **A decoder of the shore** is its decoder piece with the old letters of its word. -/
theorem treeReads_decoder (hRok : ∀ D ∈ R.decoders, ∀ a ∈ D.2.2.1, a.1 < R.letters.length)
    {d : ℕ} (hd : d ∈ decsOf R sh) :
    ∃ pt, TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh)
        (pieceKit lay R pass dec) (.decoder d) pt := by
  obtain ⟨hdl, hsh⟩ := mem_decsOf hd
  have hmem := hpc.coverDec d hdl
  rw [hsh] at hmem
  obtain ⟨π, hπ⟩ := exists_piece hpc hmem
  have h3 : (Q.tag π.val).1 = 3 := by rw [hπ]
  obtain ⟨hpar, os, hos, hsig⟩ := decoder_shape M Dt h hP hE hok hpc hRok sh π h3 (by rw [hπ])
  simp only [hπ] at hos
  have hW : ∀ a ∈ (R.decoders.getD d default).2.2.1, a.1 < R.letters.length := hRok _ (decoder_mem hdl)
  have hrel := forall₂_rems hpc hrem hW hos
  refine treeReads_of_node ht π (hsig.trans (oldSlots_map os).symm) hpar (fillReads_olds ht hok hrel) rfl
    fun p o ho => ?_
  refine (sum_olds hok (hrel.imp fun _ _ e => e.2)
    (fun z => (evenAug s lay).mat A (Cert.pslot (lay.pieces.get π)) z
      (((Cert.numOf M Dt h hP hE lay).po (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx p)) o ho).trans ?_
  have key := hdec π.val π.isLt d hπ _ (poIdxK_lt (kindOf_n Q hpc sh) p) o ho
  rw [Cert.pcT, pieces_getD] at key
  exact key

include ht hpc hrem hstrip hdec

mutual
/-- **Every good tree of the strand of a shore without marks is read by a tree of layout pieces.** -/
theorem exists_treeReads (hRok : ∀ D ∈ R.decoders, ∀ a ∈ D.2.2.1, a.1 < R.letters.length) :
    ∀ st : StrandTree, st.Good R sh → st.marks = 0 →
      ∃ pt, TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh) (pieceKit lay R pass dec) st pt
  | .copy cs, hg, hm => exists_forestReads hRok cs hg hm
  | .strip W c, hg, hm => by
    obtain ⟨pt, hpt⟩ := exists_treeReads hRok c hg.2 hm
    exact treeReads_strip ht hpc hrem hstrip W c hg.1 hpt
  | .decoder _, hg, _ => treeReads_decoder ht hpc hrem hdec hRok hg
  | .mark, _, hm => absurd hm Nat.one_ne_zero

/-- The COPY vertex of a good forest without marks is read by a tree of layout pieces. -/
theorem exists_forestReads (hRok : ∀ D ∈ R.decoders, ∀ a ∈ D.2.2.1, a.1 < R.letters.length) :
    ∀ cs : StrandForest, cs.Good R sh → cs.marks = 0 →
      ∃ pt, TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh) (pieceKit lay R pass dec) (.copy cs) pt
  | .nil, _, _ => treeReads_copy0 ht Q hpc sh
  | .cons t rest, hg, hm => by
    have hm' : t.marks + rest.marks = 0 := hm
    obtain ⟨pt₁, h₁⟩ := exists_treeReads hRok t hg.1 (by omega)
    obtain ⟨pt₂, h₂⟩ := exists_forestReads hRok rest hg.2 (by omega)
    exact treeReads_copy2 ht Q hpc sh h₁ h₂
end

end Strips

end SymPlGH.Decision.Even.Open
