module

public import SymPlGH.Even.Direct.ActualTable
public import SymPlGH.Even.Direct.RecordPlanarClosure
public import SymPlGH.Even.Direct.RecordPlanarValue
public import SymPlGH.Problem.Marked.MarkedRectangularParallel
public import SymPlGH.Problem.Marked.MarkedOperatorAssociator

/-!
# The class of compressed anchored placed operators

Lemma 14.35 (tests are glued from actual gadgets, with one
anchor per frame position of each label variable; the record lies in the family), Section 12 and
Theorem 14.1. A state of the record network on a word of ports is
**anchored** when it is a nonzero multiple of the compressed read of one placed operator
whose input is a concatenation of single anchors of the chart (each the anchor of one record
variable, read at its label) and whose output is the physical word of the ports, with the
fixed current words of the letters:

* `AnchorInput`: the input words, currents and anchor states built from single anchors by
  concatenation, with the list of the variables they read.
* `compressedRead`: a physical state read in the letter coordinates of a word through the
  isometries of its letters.
* `AnchoredClass`: the anchored states (local in the ribbon variables).
* `AnchoredClass.tensor`: the class is closed under tensor products (`parallel` of the two
  operators, the anchors concatenated).
* `AnchoredClass.unit`: the scalar `1` on the empty word, from an empty placed operator.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  (ι : P.field.K →+* K') {d : ℕ} {LabelSort Key : Type} {dimension : Key → ℕ}
  (C : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension) (sortOf : Fin d → LabelSort)
  {N : ℕ}

/-- **Concatenated single anchors** (Section 13): an input word, its currents, its anchor state at
every assignment of the labels and the variables it reads, built from the single anchors of
the chart (the anchor of the variable `k` with the sort `σ`, read at the label of `k`) by
concatenation. -/
inductive AnchorInput : (a : ℕ) → (Fin a → Bool) → (Fin a → R.PortCurrent) →
    ((Fin N → Fin d) → PortState P a) → List (Fin N) → Prop
  | empty : AnchorInput 0 Fin.elim0 Fin.elim0 (fun _ _ => 1) []
  | single (k : Fin N) (σ : LabelSort) :
      AnchorInput (C.inputWidth 1 (oneAnchor σ)) (C.inputWord 1 (oneAnchor σ)) (C.inputCurrent 1 (oneAnchor σ))
        (fun z => C.anchorState sortOf (oneAnchor σ) (fun _ => z k)) [k]
  | append {a b : ℕ} {u : Fin a → Bool} {u' : Fin b → Bool} {p : Fin a → R.PortCurrent} {p' : Fin b → R.PortCurrent}
      {ψ : (Fin N → Fin d) → PortState P a} {ψ' : (Fin N → Fin d) → PortState P b} {ks ks' : List (Fin N)} :
      AnchorInput a u p ψ ks → AnchorInput b u' p' ψ' ks' →
        AnchorInput (a+b) (Fin.append u u') (Fin.append p p') (fun z => appendState (ψ z) (ψ' z)) (ks ++ ks')

variable (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K') (current : ℕ → List R.PortCurrent)
  (dim : ℕ → ℕ) (word : ℕ → Word)

/-- The word of letters of a word of ports. -/
def portsWord (w : List (ℕ × Bool)) : Word := w.flatMap (portWord word)

/-- The letter indices of a word of ports at an assignment of the ribbons. -/
def portsColour (c : ℕ → List ℕ) (w : List (ℕ × Bool)) : List ℕ := w.flatMap (portColour c)

/-- A physical state on `b` ports read in the letter coordinates `o` of the word `W`. -/
def compressedRead (W : Word) (o : List ℕ) {b : ℕ} (X : PortState P b) : K' :=
  ∑ y : Fin b → Fin q ⊕ Fin q, star (wordEmbed fine embed W o (List.ofFn y)) * ι (X y)

/-- The ribbons of a word of ports carry valid assignments. -/
def ValidOn (c : ℕ → List ℕ) (w : List (ℕ × Bool)) : Prop := ∀ p ∈ w, Valid dim (word p.1) (c p.1)

/-- **The anchored states** (Lemma 14.35): a state on a word of ports, a function of
the ribbon assignment and of the labels, local in the ribbon variables, which at every valid
assignment is a nonzero multiple of the compressed read of one placed operator from
concatenated single anchors to the physical word of the ports, with the current words of the
letters. -/
def AnchoredClass (w : List (ℕ × Bool)) (f : (ℕ → List ℕ) → (Fin N → Fin d) → K') : Prop :=
  LocalState Prod.fst w f ∧
    ∃ (a : ℕ) (u : Fin a → Bool) (pu : Fin a → R.PortCurrent) (ψ : (Fin N → Fin d) → PortState P a)
      (ks : List (Fin N)) (b : ℕ) (v : Fin b → Bool) (pv : Fin b → R.PortCurrent)
      (G : MarkedRectangularOperator R u v pu pv) (s : K'),
      AnchorInput C sortOf a u pu ψ ks ∧ List.ofFn v = wordFine fine (portsWord word w) ∧
        List.ofFn pv = wordCurrent R current (portsWord word w) ∧ s ≠ 0 ∧
        ∀ c, ValidOn dim word c w → ∀ z,
          f c z = s * compressedRead ι fine embed (portsWord word w) (portsColour c w) (G.act (ψ z))

section Lemmas

variable {fine embed}

/-- The word embedding of a concatenation is the product of the word embeddings. -/
theorem wordEmbed_append : ∀ (W W' : Word) (as as' : List ℕ) (L L' : List (Fin q ⊕ Fin q)),
    as.length = W.length → L.length = (wordFine fine W).length →
      wordEmbed fine embed (W ++ W') (as ++ as') (L ++ L') =
        wordEmbed fine embed W as L * wordEmbed fine embed W' as' L'
  | [], W', [], as', L, L', _, hL => by
      have : L = [] := List.eq_nil_of_length_eq_zero (by simpa [wordFine] using hL)
      subst this
      simp [wordEmbed]
  | [], _, _ :: _, _, _, _, h, _ => by simp at h
  | _ :: _, _, [], _, _, _, h, _ => by simp at h
  | x :: W, W', a :: as, as', L, L', h, hL => by
      have hL' : (orFine fine x).length ≤ L.length := by
        rw [hL]
        simp [wordFine]
      simp only [List.cons_append,wordEmbed]
      rw [List.take_append_of_le_length hL',List.drop_append_of_le_length hL',
        wordEmbed_append W W' as as' (L.drop (orFine fine x).length) L' (by simpa using h)
          (by rw [List.length_drop,hL]; simp [wordFine]),mul_assoc]

/-- The port colouring has the length of the port word. -/
theorem length_portsColour {c : ℕ → List ℕ} {w : List (ℕ × Bool)} (valid : ValidOn dim word c w) :
    (portsColour c w).length = (portsWord word w).length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      simp only [portsColour,portsWord,List.flatMap_cons,List.length_append] at ih ⊢
      rw [ih fun p' hp' => valid p' (List.mem_cons_of_mem p hp')]
      have hp := (valid p List.mem_cons_self).length_eq
      simp only [portColour,portWord]
      split <;> simp [hp,WordNode.dualWord]

/-- Compressed reading of a concatenation is the product of the compressed readings. -/
theorem compressedRead_append (W W' : Word) (o o' : List ℕ) {b b' : ℕ} (X : PortState P b) (Y : PortState P b')
    (ho : o.length = W.length) (hb : b = (wordFine fine W).length) :
    compressedRead ι fine embed (W ++ W') (o ++ o') (appendState X Y) =
      compressedRead ι fine embed W o X * compressedRead ι fine embed W' o' Y := by
  unfold compressedRead
  rw [← (Fin.appendEquiv b b').sum_comp,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  have split : (Fin.appendEquiv b b') (y₁,y₂) = Fin.append y₁ y₂ := rfl
  rw [split,appendState_at,List.ofFn_fin_append,wordEmbed_append W W' o o' _ _ ho (by simp [hb]),map_mul,
    star_mul']
  ring

end Lemmas

/-- **Anchored states are closed under tensor products** (Section 13): the `parallel` of the two
placed operators, with the anchors concatenated. -/
theorem AnchoredClass.tensor {w w' : List (ℕ × Bool)} {f g : (ℕ → List ℕ) → (Fin N → Fin d) → K'}
    (hf : AnchoredClass ι C sortOf fine embed current dim word w f)
    (hg : AnchoredClass ι C sortOf fine embed current dim word w' g) :
    AnchoredClass ι C sortOf fine embed current dim word (w ++ w') fun c z => f c z * g c z := by
  obtain ⟨localF,a,u,pu,ψ,ks,b,v,pv,G,s,anchorF,wordF,currentF,sF,readF⟩ := hf
  obtain ⟨localG,a',u',pu',ψ',ks',b',v',pv',G',s',anchorG,wordG,currentG,sG,readG⟩ := hg
  refine ⟨fun c c' same => ?_,a+a',Fin.append u u',Fin.append pu pu',fun z => appendState (ψ z) (ψ' z),ks ++ ks',
    b+b',Fin.append v v',Fin.append pv pv',G.parallel G',s*s',AnchorInput.append anchorF anchorG,?_,?_,
    mul_ne_zero sF sG,fun c valid z => ?_⟩
  · funext z
    show f c z * g c z = f c' z * g c' z
    have h₁ := congrFun (localF c c' fun p hp => same p (List.mem_append_left _ hp)) z
    have h₂ := congrFun (localG c c' fun p hp => same p (List.mem_append_right _ hp)) z
    rw [h₁,h₂]
  · rw [List.ofFn_fin_append,wordF,wordG]
    simp [wordFine,portsWord,List.flatMap_append]
  · rw [List.ofFn_fin_append,currentF,currentG]
    simp [wordCurrent,portsWord,List.flatMap_append]
  · have validF : ValidOn dim word c w := fun p hp => valid p (List.mem_append_left _ hp)
    have validG : ValidOn dim word c w' := fun p hp => valid p (List.mem_append_right _ hp)
    show f c z * g c z = _
    rw [readF c validF z,readG c validG z,act_parallel]
    have hb : b = (wordFine fine (portsWord word w)).length := by
      rw [← wordF]
      simp
    have split : portsWord word (w ++ w') = portsWord word w ++ portsWord word w' := by
      simp [portsWord]
    have splitC : portsColour c (w ++ w') = portsColour c w ++ portsColour c w' := by
      simp [portsColour]
    rw [split,splitC,compressedRead_append ι _ _ _ _ _ _ (length_portsColour dim word validF) hb]
    ring

/-- **The unit** (Section 13): the scalar `1` on the empty word, from an empty placed operator with
a nonzero table. -/
theorem AnchoredClass.unit
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0) :
    AnchoredClass (N := N) ι C sortOf fine embed current dim word [] fun _ _ => 1 := by
  obtain ⟨G,nonzero⟩ := empty
  have scalar : ι (G.table Fin.elim0 Fin.elim0) ≠ 0 := (map_ne_zero ι).mpr nonzero
  refine ⟨fun _ _ _ => rfl,0,Fin.elim0,Fin.elim0,fun _ _ => 1,[],0,Fin.elim0,Fin.elim0,G,
    (ι (G.table Fin.elim0 Fin.elim0))⁻¹,AnchorInput.empty,by simp [portsWord,wordFine],
    by simp [portsWord,wordCurrent],inv_ne_zero scalar,fun c _ z => ?_⟩
  have one : compressedRead ι fine embed (portsWord word []) (portsColour c []) (G.act fun _ => 1) =
      ι (G.table Fin.elim0 Fin.elim0) := by
    simp only [compressedRead,portsWord,portsColour,List.flatMap_nil]
    rw [Fintype.sum_unique]
    simp only [List.ofFn_zero,wordEmbed,star_one,one_mul,act,Matrix.mulVec,dotProduct,Fintype.sum_unique,mul_one]
    rfl
  rw [one,inv_mul_cancel₀ scalar]

end SymPlGH.Record.Direct
