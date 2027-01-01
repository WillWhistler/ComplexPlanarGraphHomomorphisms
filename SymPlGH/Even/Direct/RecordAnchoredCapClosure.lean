module

public import SymPlGH.Even.Direct.RecordAnchoredCap
public import SymPlGH.Even.Direct.WordProjections

/-!
# Anchored states are closed under the cap of the two ends of a ribbon

Lemma 14.23 (the remaining edges are cut and restored
by genuine caps), Lemma 14.34 (caps of letters among the completed local
maps), Section 14 (the range projections are actual). The cap of two
adjacent ports of one ribbon of an anchored state is anchored: the placed operator is followed
by the parallel of the projection of the ports before, the cap of the two ports and the
projection of the ports after.

* `compressedTable`: the compressed table of an operator at one input colouring;
  `compressedRead_act`, `compressedTable_parallel`.
* `AnchoredClass.cap`: the closure, from a placed cap of the two ends whose table is a nonzero
  multiple of their pairing and from placed projections of the two flanking words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  (ι : P.field.K →+* K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K')

/-- The compressed table of an operator at the input colouring `t`: its output read in the
letter coordinates `o` of the word `W`. -/
def compressedTable {a b : ℕ} (W : Word) (o : List ℕ)
    (M : Matrix (Fin b → Fin q ⊕ Fin q) (Fin a → Fin q ⊕ Fin q) P.field.K) (t : Fin a → Fin q ⊕ Fin q) : K' :=
  ∑ y, star (wordEmbed fine embed W o (List.ofFn y)) * ι (M y t)

variable {ι fine embed}

/-- Compressed reading of an acted state is the sum of the compressed table against the state. -/
theorem compressedRead_act {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {pu : Fin a → R.PortCurrent}
    {pv : Fin b → R.PortCurrent} (G : MarkedRectangularOperator R u v pu pv) (W : Word) (o : List ℕ)
    (Y : PortState P a) :
    compressedRead ι fine embed W o (G.act Y) = ∑ t, compressedTable ι fine embed W o G.table t * ι (Y t) := by
  unfold compressedRead compressedTable
  simp only [act,Matrix.mulVec,dotProduct,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The compressed table of a parallel composition is the product of the compressed tables. -/
theorem compressedTable_parallel {a₁ a₂ b₁ b₂ : ℕ} {u₁ : Fin a₁ → Bool} {v₁ : Fin b₁ → Bool}
    {u₂ : Fin a₂ → Bool} {v₂ : Fin b₂ → Bool} {p₁ : Fin a₁ → R.PortCurrent} {q₁ : Fin b₁ → R.PortCurrent}
    {p₂ : Fin a₂ → R.PortCurrent} {q₂ : Fin b₂ → R.PortCurrent}
    (A : MarkedRectangularOperator R u₁ v₁ p₁ q₁) (B : MarkedRectangularOperator R u₂ v₂ p₂ q₂)
    (W₁ W₂ : Word) (o₁ o₂ : List ℕ) (ho : o₁.length = W₁.length) (hb : b₁ = (wordFine fine W₁).length)
    (t₁ : Fin a₁ → Fin q ⊕ Fin q) (t₂ : Fin a₂ → Fin q ⊕ Fin q) :
    compressedTable ι fine embed (W₁ ++ W₂) (o₁ ++ o₂) (A.parallel B).table (Fin.append t₁ t₂) =
      compressedTable ι fine embed W₁ o₁ A.table t₁ * compressedTable ι fine embed W₂ o₂ B.table t₂ := by
  unfold compressedTable
  rw [sum_append (fun y : Fin (b₁+b₂) → Fin q ⊕ Fin q => star (wordEmbed fine embed (W₁ ++ W₂) (o₁ ++ o₂)
    (List.ofFn y)) * ι ((A.parallel B).table y (Fin.append t₁ t₂))),Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  rw [List.ofFn_fin_append,wordEmbed_append W₁ W₂ o₁ o₂ _ _ ho (by simp [hb]),table_parallel,star_mul',
    map_mul]
  ring

/-- The compressed table of the empty word is the embedded entry. -/
theorem compressedTable_empty {a : ℕ} (M : Matrix (Fin 0 → Fin q ⊕ Fin q) (Fin a → Fin q ⊕ Fin q) P.field.K)
    (t : Fin a → Fin q ⊕ Fin q) : compressedTable ι fine embed [] [] M t = ι (M Fin.elim0 t) := by
  unfold compressedTable
  rw [Fintype.sum_unique]
  simp only [List.ofFn_zero,wordEmbed,star_one,one_mul]
  congr 2

/-- A sum over functions is unchanged by recasting the domain. -/
theorem sum_cast {α M : Type} [Fintype α] [AddCommMonoid M] {b b' : ℕ} (h : b' = b) (F : (Fin b → α) → M) :
    ∑ T : Fin b' → α, F (T ∘ Fin.cast h.symm) = ∑ y, F y := by
  subst h
  rfl

/-- The list of a recast function is the list of the function. -/
theorem ofFn_cast {α : Type} {b b' : ℕ} (h : b' = b) (T : Fin b' → α) : List.ofFn (T ∘ Fin.cast h.symm) = List.ofFn T := by
  subst h
  rfl

section Cap

variable {d : ℕ} {LabelSort Key : Type} {dimension : Key → ℕ}
  {C : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension} {sortOf : Fin d → LabelSort} {N : ℕ}
  {current : ℕ → List R.PortCurrent} {dim : ℕ → ℕ} {word : ℕ → Word}

omit [Field K'] [StarRing K'] in
/-- The current word has the length of the fine word. -/
theorem length_wordCurrent (currentLength : ∀ x, (current x).length = (fine x).length) (W : Word) :
    (wordCurrent R current W).length = (wordFine fine W).length := by
  induction W with
  | nil => rfl
  | cons x W ih =>
      simp only [wordCurrent,wordFine,List.flatMap_cons,List.length_append] at ih ⊢
      rw [ih]
      congr 1
      unfold orCurrent orFine
      split <;> simp [currentLength]

/-- The list of the currents of a list is the list. -/
alias ofFn_currentAt := SymPlGH.Record.Direct.ofFn_currentAt_eq

/-- The port colouring is a valid assignment of the port word. -/
theorem valid_portColour {c : ℕ → List ℕ} {p : ℕ × Bool} (valid : Valid dim (word p.1) (c p.1)) :
    Valid dim (portWord word p) (portColour c p) := by
  unfold portWord portColour
  split
  · unfold WordNode.dualWord
    apply List.forall₂_map_left_iff.mpr
    exact List.forall₂_reverse_iff.mpr valid
  · exact valid

/-- The ports colouring is a valid assignment of the ports word. -/
theorem valid_portsColour {c : ℕ → List ℕ} {w : List (ℕ × Bool)} (valid : ValidOn dim word c w) :
    Valid dim (portsWord word w) (portsColour c w) := by
  induction w with
  | nil => exact List.Forall₂.nil
  | cons p w ih =>
      simp only [portsWord,portsColour,List.flatMap_cons]
      exact List.rel_append (valid_portColour (valid p List.mem_cons_self))
        (ih fun p' hp' => valid p' (List.mem_cons_of_mem p hp'))

/-- **The cap of the two ends of a ribbon** (Lemmas 14.23 and 14.34): if an anchored state lives on
`w₁ ++ p:: p':: w₂`, with `p` and `p'` on one ribbon that no other port of the word reads,
then the sum over that ribbon is anchored on `w₁ ++ w₂`. The placed operator is followed by
the parallel of a placed projection of the ports of `w₁`, a placed cap of `p` and `p'` and a
placed projection of the ports of `w₂`; the projections read as nonzero multiples of the
identity and the cap as a nonzero multiple of the pairing of the two ends. -/
theorem AnchoredClass.cap (currentLength : ∀ x, (current x).length = (fine x).length)
    {w₁ w₂ : List (ℕ × Bool)} {p p' : ℕ × Bool} (fresh : p.1 ∉ (w₁ ++ w₂).map Prod.fst)
    {c₁ : K'} (hc₁ : c₁ ≠ 0)
    (I₁ : MarkedRectangularOperator R (wordFine fine (portsWord word w₁)).get (wordFine fine (portsWord word w₁)).get
      (currentAt R (wordCurrent R current (portsWord word w₁))) (currentAt R (wordCurrent R current (portsWord word w₁))))
    (proj₁ : ∀ o, Valid dim (portsWord word w₁) o → ∀ t, compressedTable ι fine embed (portsWord word w₁) o I₁.table t =
      c₁ * star (wordEmbed fine embed (portsWord word w₁) o (List.ofFn t)))
    {c₂ : K'} (hc₂ : c₂ ≠ 0)
    (I₂ : MarkedRectangularOperator R (wordFine fine (portsWord word w₂)).get (wordFine fine (portsWord word w₂)).get
      (currentAt R (wordCurrent R current (portsWord word w₂))) (currentAt R (wordCurrent R current (portsWord word w₂))))
    (proj₂ : ∀ o, Valid dim (portsWord word w₂) o → ∀ t, compressedTable ι fine embed (portsWord word w₂) o I₂.table t =
      c₂ * star (wordEmbed fine embed (portsWord word w₂) o (List.ofFn t)))
    {κ : K'} (hκ : κ ≠ 0)
    (Cap : MarkedRectangularOperator R (Fin.append (wordFine fine (portWord word p)).get (wordFine fine (portWord word p')).get)
      (Fin.elim0 : Fin 0 → Bool)
      (Fin.append (currentAt R (wordCurrent R current (portWord word p))) (currentAt R (wordCurrent R current (portWord word p'))))
      (Fin.elim0 : Fin 0 → R.PortCurrent))
    (capRead : ∀ tX tX', ι (Cap.table Fin.elim0 (Fin.append tX tX')) = κ * sumOver dim (word p.1) (fun x =>
      star (wordEmbed fine embed (portWord word p) (portColour (fun _ => x) p) (List.ofFn tX)) *
        star (wordEmbed fine embed (portWord word p') (portColour (fun _ => x) p') (List.ofFn tX'))))
    (same : p'.1 = p.1)
    {f : (ℕ → List ℕ) → (Fin N → Fin d) → K'}
    (hf : AnchoredClass ι C sortOf fine embed current dim word (w₁ ++ p :: p' :: w₂) f) :
    AnchoredClass ι C sortOf fine embed current dim word (w₁ ++ w₂)
      (fun c z => sumOver dim (word p.1) (fun x => f (Function.update c p.1 x) z)) := by
  obtain ⟨localF,a,u,pu,ψ,ks,b,v,pv,G,s,anchor,wordF,currentF,sF,readF⟩ := hf
  -- the words
  let W₁ := portsWord word w₁
  let X := portWord word p
  let X' := portWord word p'
  let W₂ := portsWord word w₂
  have splitW : portsWord word (w₁ ++ p :: p' :: w₂) = W₁ ++ (X ++ (X' ++ W₂)) := by
    simp [W₁,X,X',W₂,portsWord]
  have fineSplit : ∀ U V : Word, wordFine fine (U ++ V) = wordFine fine U ++ wordFine fine V := fun U V => by
    simp [wordFine]
  have currentSplit : ∀ U V : Word, wordCurrent R current (U ++ V) = wordCurrent R current U ++ wordCurrent R current V :=
    fun U V => by simp [wordCurrent]
  -- the composite after the operator
  let H := (I₁.parallel Cap).parallel I₂
  have inputWord : List.ofFn v = List.ofFn (Fin.append (Fin.append (wordFine fine W₁).get
      (Fin.append (wordFine fine X).get (wordFine fine X').get)) (wordFine fine W₂).get) := by
    rw [wordF,splitW]
    simp only [List.ofFn_fin_append,List.ofFn_get,fineSplit,List.append_assoc]
  let cur : (U : Word) → Fin (wordFine fine U).length → R.PortCurrent := fun U => currentAt R (wordCurrent R current U)
  have inputCurrent : List.ofFn pv = List.ofFn (Fin.append (Fin.append (cur W₁)
      (Fin.append (cur X) (cur X'))) (cur W₂)) := by
    rw [currentF,splitW]
    simp only [cur,List.ofFn_fin_append,ofFn_currentAt _ (length_wordCurrent currentLength _),currentSplit,
      List.append_assoc]
  obtain ⟨h,G₂,hG₂⟩ := exists_recast G inputWord inputCurrent
  let G' := G₂.series H
  have actG₂ : ∀ (Y : PortState P a) T, G₂.act Y T = G.act Y (T ∘ Fin.cast h.symm) := by
    intro Y T
    simp only [act,Matrix.mulVec,dotProduct,hG₂]
  have e₁ : ∀ r ∈ w₁, r.1 ≠ p.1 := fun r hr h => fresh (List.mem_map.mpr ⟨r,List.mem_append_left _ hr,h⟩)
  have e₂ : ∀ r ∈ w₂, r.1 ≠ p.1 := fun r hr h => fresh (List.mem_map.mpr ⟨r,List.mem_append_right _ hr,h⟩)
  have coloursAway : ∀ (c : ℕ → List ℕ) (x : List ℕ) (w : List (ℕ × Bool)), (∀ r ∈ w, r.1 ≠ p.1) →
      portsColour (Function.update c p.1 x) w = portsColour c w := by
    intro c x w away
    refine List.flatMap_congr fun r hr => ?_
    simp only [portColour,Function.update_of_ne (away r hr)]
  have coloursAt : ∀ (c : ℕ → List ℕ) (x : List ℕ) (r : ℕ × Bool), r.1 = p.1 →
      portColour (Function.update c p.1 x) r = portColour (fun _ => x) r := by
    intro c x r hr
    simp only [portColour,hr,Function.update_self]
  have coloursWhole : ∀ (c : ℕ → List ℕ) (x : List ℕ),
      portsColour (Function.update c p.1 x) (w₁ ++ p :: p' :: w₂) =
        portsColour c w₁ ++ (portColour (fun _ => x) p ++ (portColour (fun _ => x) p' ++ portsColour c w₂)) := by
    intro c x
    rw [show portsColour (Function.update c p.1 x) (w₁ ++ p :: p' :: w₂) =
      portsColour (Function.update c p.1 x) w₁ ++ (portColour (Function.update c p.1 x) p ++
        (portColour (Function.update c p.1 x) p' ++ portsColour (Function.update c p.1 x) w₂)) by
      simp [portsColour],coloursAway c x w₁ e₁,coloursAway c x w₂ e₂,coloursAt c x p rfl,coloursAt c x p' same]
  -- the new state
  refine ⟨fun c c' agree => ?_,a,u,pu,ψ,ks,_,Fin.append (Fin.append (wordFine fine W₁).get (Fin.elim0 : Fin 0 → Bool))
    (wordFine fine W₂).get,Fin.append (Fin.append (cur W₁) (Fin.elim0 : Fin 0 → R.PortCurrent)) (cur W₂),G',
    s * (c₁ * κ * c₂)⁻¹,anchor,?_,?_,mul_ne_zero sF (inv_ne_zero (mul_ne_zero (mul_ne_zero hc₁ hκ) hc₂)),
    fun c valid z => ?_⟩
  · funext z
    show sumOver dim (word p.1) (fun x => f (Function.update c p.1 x) z) =
      sumOver dim (word p.1) (fun x => f (Function.update c' p.1 x) z)
    congr 1
    funext x
    refine congrFun (localF _ _ fun r hr => ?_) z
    by_cases hr' : r.1 = p.1
    · rw [hr',Function.update_self,Function.update_self]
    · rw [Function.update_of_ne hr',Function.update_of_ne hr']
      apply agree r
      simp only [List.mem_append,List.mem_cons] at hr ⊢
      rcases hr with h | rfl | rfl | h
      · exact Or.inl h
      · exact absurd rfl hr'
      · exact absurd same hr'
      · exact Or.inr h
  · simp only [List.ofFn_fin_append,List.ofFn_get,List.ofFn_zero,List.append_nil]
    simp [W₁,W₂,portsWord,fineSplit]
  · simp only [cur,List.ofFn_fin_append,ofFn_currentAt _ (length_wordCurrent currentLength _),List.ofFn_zero,
      List.append_nil]
    simp [W₁,W₂,portsWord,currentSplit]
  -- the read
  have valid₁ : ValidOn dim word c w₁ := fun r hr => valid r (List.mem_append_left _ hr)
  have valid₂ : ValidOn dim word c w₂ := fun r hr => valid r (List.mem_append_right _ hr)
  let o₁ := portsColour c w₁
  let o₂ := portsColour c w₂
  have lo₁ : o₁.length = W₁.length := length_portsColour dim word valid₁
  have lo₂ : o₂.length = W₂.length := length_portsColour dim word valid₂
  -- the state before the cap, as a sum over the ribbon
  have before : sumOver dim (word p.1) (fun x => f (Function.update c p.1 x) z) =
      s * sumOver dim (word p.1) (fun x => compressedRead ι fine embed (W₁ ++ (X ++ (X' ++ W₂)))
        (o₁ ++ (portColour (fun _ => x) p ++ (portColour (fun _ => x) p' ++ o₂))) (G.act (ψ z))) := by
    rw [← sumOver_mul_left]
    refine sumOver_congr dim _ fun x hx => ?_
    have validX : ValidOn dim word (Function.update c p.1 x) (w₁ ++ p :: p' :: w₂) := by
      intro r hr
      by_cases hr' : r.1 = p.1
      · rw [hr',Function.update_self]
        exact hx
      · rw [Function.update_of_ne hr']
        simp only [List.mem_append,List.mem_cons] at hr
        rcases hr with h | rfl | rfl | h
        · exact valid₁ r h
        · exact absurd rfl hr'
        · exact absurd same hr'
        · exact valid₂ r h
    rw [readF _ validX z,splitW,coloursWhole]
  let px := fun x : List ℕ => portColour (fun _ => x) p
  let qx := fun x : List ℕ => portColour (fun _ => x) p'
  have splitFour : ∀ F : (Fin (((wordFine fine W₁).length + ((wordFine fine X).length + (wordFine fine X').length)) +
      (wordFine fine W₂).length) → Fin q ⊕ Fin q) → K',
      ∑ T, F T = ∑ t₁ : Fin (wordFine fine W₁).length → Fin q ⊕ Fin q,
        ∑ tX : Fin (wordFine fine X).length → Fin q ⊕ Fin q, ∑ tX' : Fin (wordFine fine X').length → Fin q ⊕ Fin q,
          ∑ t₂ : Fin (wordFine fine W₂).length → Fin q ⊕ Fin q, F (Fin.append (Fin.append t₁ (Fin.append tX tX')) t₂) := by
    intro F
    rw [sum_append (M := K'),sum_append (M := K')]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [sum_append (M := K') (fun tXX => ∑ t₂, F (Fin.append (Fin.append t₁ tXX) t₂))]
  have rhs : ∀ x, Valid dim (word p.1) x → compressedRead ι fine embed (W₁ ++ (X ++ (X' ++ W₂)))
      (o₁ ++ (px x ++ (qx x ++ o₂))) (G.act (ψ z)) =
      ∑ t₁ : Fin (wordFine fine W₁).length → Fin q ⊕ Fin q, ∑ tX : Fin (wordFine fine X).length → Fin q ⊕ Fin q,
        ∑ tX' : Fin (wordFine fine X').length → Fin q ⊕ Fin q, ∑ t₂ : Fin (wordFine fine W₂).length → Fin q ⊕ Fin q,
          star (wordEmbed fine embed W₁ o₁ (List.ofFn t₁)) * star (wordEmbed fine embed X (px x) (List.ofFn tX)) *
            star (wordEmbed fine embed X' (qx x) (List.ofFn tX')) * star (wordEmbed fine embed W₂ o₂ (List.ofFn t₂)) *
              ι (G₂.act (ψ z) (Fin.append (Fin.append t₁ (Fin.append tX tX')) t₂)) := by
    intro x hx
    have lpx : (px x).length = X.length := (valid_portColour (word := word) (c := fun _ => x) (p := p) hx).length_eq.symm
    have lqx : (qx x).length = X'.length := (valid_portColour (word := word) (c := fun _ => x) (p := p')
      (by simpa [same] using hx)).length_eq.symm
    unfold compressedRead
    rw [← sum_cast h (fun y => star (wordEmbed fine embed (W₁ ++ (X ++ (X' ++ W₂))) (o₁ ++ (px x ++ (qx x ++ o₂)))
      (List.ofFn y)) * ι (G.act (ψ z) y))]
    simp only [ofFn_cast h,← actG₂]
    rw [splitFour]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun tX _ => Finset.sum_congr rfl fun tX' _ =>
      Finset.sum_congr rfl fun t₂ _ => ?_
    rw [List.ofFn_fin_append,List.ofFn_fin_append,List.ofFn_fin_append,List.append_assoc,List.append_assoc,
      wordEmbed_append _ _ _ _ _ _ lo₁ (by simp),wordEmbed_append _ _ _ _ _ _ lpx (by simp),
      wordEmbed_append _ _ _ _ _ _ lqx (by simp),star_mul',star_mul',star_mul']
    ring
  have key : compressedRead ι fine embed (W₁ ++ W₂) (o₁ ++ o₂) (G'.act (ψ z)) =
      c₁ * κ * c₂ * sumOver dim (word p.1) (fun x => compressedRead ι fine embed (W₁ ++ (X ++ (X' ++ W₂)))
        (o₁ ++ (px x ++ (qx x ++ o₂))) (G.act (ψ z))) := by
    rw [sumOver_congr dim _ rhs]
    simp only [sumOver_finset_sum,Finset.mul_sum]
    rw [act_series,compressedRead_act,splitFour]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun tX _ => Finset.sum_congr rfl fun tX' _ =>
      Finset.sum_congr rfl fun t₂ _ => ?_
    rw [show W₁ ++ W₂ = (W₁ ++ []) ++ W₂ by simp,show o₁ ++ o₂ = (o₁ ++ []) ++ o₂ by simp,
      compressedTable_parallel (I₁.parallel Cap) I₂ (W₁ ++ []) W₂ (o₁ ++ []) o₂ (by simp [lo₁])
        (by simp only [List.append_nil,Nat.add_zero]; rfl),
      compressedTable_parallel I₁ Cap W₁ [] o₁ [] lo₁ rfl,proj₁ o₁ (valid_portsColour valid₁) t₁,
      compressedTable_empty,capRead,proj₂ o₂ (valid_portsColour valid₂) t₂]
    have regroup : (fun x => star (wordEmbed fine embed W₁ o₁ (List.ofFn t₁)) * star (wordEmbed fine embed X (px x)
        (List.ofFn tX)) * star (wordEmbed fine embed X' (qx x) (List.ofFn tX')) * star (wordEmbed fine embed W₂ o₂
        (List.ofFn t₂)) * ι (G₂.act (ψ z) (Fin.append (Fin.append t₁ (Fin.append tX tX')) t₂))) =
        fun x => (star (wordEmbed fine embed W₁ o₁ (List.ofFn t₁)) * star (wordEmbed fine embed W₂ o₂ (List.ofFn t₂)) *
          ι (G₂.act (ψ z) (Fin.append (Fin.append t₁ (Fin.append tX tX')) t₂))) *
          (star (wordEmbed fine embed X (px x) (List.ofFn tX)) * star (wordEmbed fine embed X' (qx x) (List.ofFn tX'))) := by
      funext x
      ring
    rw [regroup,sumOver_mul_left]
    ring
  show sumOver dim (word p.1) (fun x => f (Function.update c p.1 x) z) = _
  rw [before,show portsWord word (w₁ ++ w₂) = W₁ ++ W₂ by simp [W₁,W₂,portsWord],
    show portsColour c (w₁ ++ w₂) = o₁ ++ o₂ by simp [o₁,o₂,portsColour],key]
  field_simp
  rfl

end Cap

end SymPlGH.Record.Direct
