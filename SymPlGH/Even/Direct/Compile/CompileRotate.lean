module

public import SymPlGH.Even.Direct.Compile.CompileWords
public import SymPlGH.Even.Direct.PassageAlgebra

/-!
# Rotating a state by one port

Lemma 14.23 (the planar expression of a drawing reads every
node state along its rotation) and Theorem 14.1 (the genuine duality of words). A state `t : 1 → P R`
of a word `P` followed by a word `R` is turned into the state `R P` by the snake
`(cap_P ⊗ I_R ⊗ I_P)(I_{Pᵛ} ⊗ t ⊗ I_P) cup_{Pᵛ}` (`rotateExpr`): the cup of the dual word creates
`Pᵛ P`, the state is inserted between them and the cap of `P` closes `Pᵛ` against the first word of
the state. With genuine cups and caps it denotes the rotated state (`wdenotes_rotateExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-- A valid assignment of a concatenation splits into valid assignments of the two parts. -/
theorem valid_append_iff {D : ℕ → ℕ} {A B : Word} {o : List ℕ} :
    Valid D (A ++ B) o ↔ ∃ x y, o = x ++ y ∧ Valid D A x ∧ Valid D B y := by
  constructor
  · intro h
    exact ⟨o.take A.length,o.drop A.length,(List.take_append_drop _ _).symm,h.take_append,h.drop_append⟩
  · rintro ⟨x,y,rfl,hx,hy⟩
    exact List.rel_append hx hy

/-- A valid assignment has the length of the word. -/
theorem Valid.length {D : ℕ → ℕ} {A : Word} {o : List ℕ} (h : Valid D A o) : o.length = A.length :=
  h.length_eq.symm

/-- The only valid assignment of the empty word is empty. -/
theorem valid_nil_iff {D : ℕ → ℕ} {o : List ℕ} : Valid D [] o ↔ o = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact List.Forall₂.nil

/-- Reversing a valid assignment gives a valid assignment of the dual word. -/
theorem valid_reverse {D : ℕ → ℕ} {W : Word} {o : List ℕ} (h : Valid D W o) :
    Valid D (WordNode.dualWord W) o.reverse := by
  unfold Valid WordNode.dualWord at *
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_reverse_iff.mpr h

/-- The port word of a flipped port is the dual of the port word. -/
theorem portWordAt_flip (ws : WordProgram) (a : ℕ) (b : Bool) :
    portWordAt ws (a,!b) = WordNode.dualWord (portWordAt ws (a,b)) := by
  cases b <;> simp [portWordAt, dualWord_dualWord]

/-- The sum over a dual word of a function of the reversed assignment. -/
theorem sumOver_dual_delta {K : Type} [CommRing K] (D : ℕ → ℕ) (P : Word) (p : List ℕ) (hp : Valid D P p)
    (f : List ℕ → K) :
    sumOver D (WordNode.dualWord P) (fun q => (if p = q.reverse then 1 else 0) * f q) = f p.reverse := by
  rw [sumOver_dualWord]
  simp only [List.reverse_reverse]
  exact MagicBlocks.sumOver_delta D P p hp (fun m => f m.reverse)

variable {n : ℕ} {S : CouponSignature n}

/-- **The rotation of a state by one port**: the state `c : 1 → P R` becomes `1 → R P`, where `P` is
the word at `w`, `idRest` the identity of `R`. -/
def rotateExpr (w : ℕ × Bool) (c idRest : CExpr S) : CExpr S :=
  .comp (.comp (.cup (w.1,!w.2)) (.tensor (.tensor (.identity (w.1,!w.2)) c) (.identity w)))
    (.tensor (.tensor (.cap w) idRest) (.identity w))

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {ws : WordProgram} {D : ℕ → ℕ}

/-- **The snake** (Section 14): from a cup `1 → Q P`, a cap `Q P → 1` (`Q` the dual of
`P`), identities of `Q`, `P`, `R` and a state `F` of `P R`, the composite
`(cap ⊗ I_R ⊗ I_P)(I_Q ⊗ t ⊗ I_P) cup` is the state of `R P` reading `F` at the rotated list. -/
theorem wdenotes_snake {cupE capE idQ idP idR c : CExpr S} {P Q R : Word} {F : List ℕ → K}
    (hQP : Q = WordNode.dualWord P)
    (fitP : Fits dim X.letterOf D P) (fitQ : Fits dim X.letterOf D Q) (fitR : Fits dim X.letterOf D R)
    (hcup : WDenotes dim mat X ws cupE [] (Q ++ P) (cupRep Q.length))
    (hcap : WDenotes dim mat X ws capE (Q ++ P) [] (capRep P.length))
    (hidQ : WDenotes dim mat X ws idQ Q Q fun o i => if o = i then 1 else 0)
    (hidP : WDenotes dim mat X ws idP P P fun o i => if o = i then 1 else 0)
    (hidR : WDenotes dim mat X ws idR R R fun o i => if o = i then 1 else 0)
    (hc : WDenotes dim mat X ws c [] (P ++ R) fun o _ => F o) :
    WDenotes dim mat X ws (.comp (.comp cupE (.tensor (.tensor idQ c) idP)) (.tensor (.tensor capE idR) idP))
      [] (R ++ P) fun o _ => F (o.drop R.length ++ o.take R.length) := by
  have lenQ : Q.length = P.length := by rw [hQP]; simp [WordNode.dualWord]
  have hPQ' : WordNode.dualWord Q = P := by rw [hQP, dualWord_dualWord]
  -- the middle layer `I_Q ⊗ t ⊗ I_P`, read as a delta
  have midA := (wdenotes_tensor (wdenotes_tensor hidQ hc) hidP).cast (by simp : (Q ++ []) ++ P = Q ++ P) rfl
  have midB := midA.congr_valid (G' := fun o i =>
      if i = o.take Q.length ++ o.drop (Q.length + (P.length + R.length)) then
        F ((o.drop Q.length).take (P.length + R.length)) else 0) (fitQ.append fitP)
      ((fitQ.append (fitP.append fitR)).append fitP) (by
    intro o i ho hi
    obtain ⟨x,u,rfl,hx,hu⟩ := valid_append_iff.mp ho
    obtain ⟨q,y,rfl,hq,hy⟩ := valid_append_iff.mp hx
    obtain ⟨q',u',rfl,hq',hu'⟩ := valid_append_iff.mp hi
    have l1 := hq.length; have l2 := hy.length; have l3 := hq'.length; have l4 := hu.length
    have l5 := hu'.length
    simp only [List.length_append, List.length_nil, Nat.add_zero]
    rw [List.append_assoc q y u]
    simp only [List.take_left' l1, List.drop_left' l1, List.take_left' l3, List.drop_left' l3]
    rw [show Q.length + (P.length + R.length) = (q ++ y).length by simp [l1, l2]]
    rw [← List.append_assoc, List.take_left' rfl, List.drop_left' rfl, List.take_left' l1, List.drop_left' l1]
    rw [show P.length + R.length = y.length by simp [l2]]
    rw [List.take_left' rfl, List.take_of_length_le (le_of_eq l3)]
    by_cases h1 : q = q' <;> by_cases h2 : u = u'
    · subst h1 h2; simp
    · have : ¬ (q' ++ u' = q ++ u) := fun e => h2 (List.append_inj e (by rw [l1, l3])).2.symm
      simp [this]; intros; simp_all
    · have : ¬ (q' ++ u' = q ++ u) := fun e => h1 (List.append_inj e (by rw [l1, l3])).1.symm
      simp [this]; intros; simp_all
    · have : ¬ (q' ++ u' = q ++ u) := fun e => h1 (List.append_inj e (by rw [l1, l3])).1.symm
      simp [this]; intros; simp_all)
  have fitM : Fits dim X.letterOf D ((Q ++ (P ++ R)) ++ P) := (fitQ.append (fitP.append fitR)).append fitP
  -- the inner state `(I_Q ⊗ t ⊗ I_P) cup`
  have innerA := wdenotes_comp hcup midB (fitQ.append fitP)
  have innerB := innerA.congr_valid (G' := fun o _ =>
      if o.drop (Q.length + (P.length + R.length)) = (o.take Q.length).reverse then
        F ((o.drop Q.length).take (P.length + R.length)) else 0) (fun a h => absurd h List.not_mem_nil) fitM (by
    intro o i ho hi
    rw [valid_nil_iff] at hi
    subst hi
    obtain ⟨x,u,rfl,hx,hu⟩ := valid_append_iff.mp ho
    obtain ⟨q,y,rfl,hq,hy⟩ := valid_append_iff.mp hx
    have l1 := hq.length; have l2 := hy.length; have l4 := hu.length
    have e1 : (q ++ y ++ u).take Q.length = q := by rw [List.append_assoc, List.take_left' l1]
    have e2 : (q ++ y ++ u).drop (Q.length + (P.length + R.length)) = u := by
      rw [show Q.length + (P.length + R.length) = (q ++ y).length by simp [l1, l2], List.drop_left' rfl]
    simp only [e1, e2]
    have valid : Valid D (Q ++ P) (q ++ u) := List.rel_append hq hu
    have swap : ∀ m : List ℕ, (if m = q ++ u then F ((q ++ y ++ u).drop Q.length |>.take (P.length + R.length))
        else 0) * cupRep Q.length m [] =
        (if q ++ u = m then 1 else 0) * (F ((q ++ y ++ u).drop Q.length |>.take (P.length + R.length)) *
          cupRep Q.length m []) := by
      intro m
      by_cases h : m = q ++ u
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [swap]
    rw [MagicBlocks.sumOver_delta D (Q ++ P) (q ++ u) valid]
    unfold cupRep
    rw [List.take_left' l1, List.drop_left' l1]
    simp)
  -- the outer map `cap ⊗ I_R ⊗ I_P`
  have outerA := (wdenotes_tensor (wdenotes_tensor hcap hidR) hidP).cast
    (by simp : ((Q ++ P) ++ R) ++ P = (Q ++ (P ++ R)) ++ P) (by simp : ([] ++ R) ++ P = R ++ P)
  have outerB := outerA.congr_valid (G' := fun o m =>
      if m.drop Q.length = (m.take Q.length).reverse ++ o then 1 else 0) fitM (fitR.append fitP) (by
    intro o m ho hm
    obtain ⟨r,p,rfl,hr,hp⟩ := valid_append_iff.mp ho
    obtain ⟨x,u,rfl,hx,hu⟩ := valid_append_iff.mp hm
    obtain ⟨q,y,rfl,hq,hy⟩ := valid_append_iff.mp hx
    obtain ⟨s',t,rfl,hs,ht⟩ := valid_append_iff.mp hy
    have l1 := hq.length; have l2 := hs.length; have l3 := ht.length; have l4 := hu.length
    have l5 := hr.length; have l6 := hp.length
    have hm1 : (q ++ (s' ++ t) ++ u).take (Q ++ P ++ R).length = q ++ s' ++ t := by
      rw [show (Q ++ P ++ R).length = (q ++ s' ++ t).length by simp [l1, l2, l3]]
      rw [show q ++ (s' ++ t) ++ u = (q ++ s' ++ t) ++ u by simp, List.take_left' rfl]
    have hm2 : (q ++ (s' ++ t) ++ u).drop (Q ++ P ++ R).length = u := by
      rw [show (Q ++ P ++ R).length = (q ++ s' ++ t).length by simp [l1, l2, l3]]
      rw [show q ++ (s' ++ t) ++ u = (q ++ s' ++ t) ++ u by simp, List.drop_left' rfl]
    have hm3 : (q ++ s' ++ t).take (Q ++ P).length = q ++ s' := by
      rw [show (Q ++ P).length = (q ++ s').length by simp [l1, l2], List.take_left' rfl]
    have hm4 : (q ++ s' ++ t).drop (Q ++ P).length = t := by
      rw [show (Q ++ P).length = (q ++ s').length by simp [l1, l2], List.drop_left' rfl]
    have ho1 : (r ++ p).take ([] ++ R).length = r := by simp [List.take_left' l5]
    have ho2 : (r ++ p).drop ([] ++ R).length = p := by simp [List.drop_left' l5]
    have hm5 : (q ++ (s' ++ t) ++ u).drop Q.length = s' ++ t ++ u := by
      rw [List.append_assoc, List.drop_left' l1, List.append_assoc]
    have hm6 : (q ++ (s' ++ t) ++ u).take Q.length = q := by
      rw [List.append_assoc, List.take_left' l1]
    have hc1 : (q ++ s').drop P.length = s' := by rw [← lenQ, List.drop_left' l1]
    have hc2 : (q ++ s').take P.length = q := by rw [← lenQ, List.take_left' l1]
    rw [hm1, hm2, hm3, hm4, ho1, ho2, hm5, hm6]
    simp only [List.length_nil, List.take_zero, List.drop_zero, capRep, true_and, hc1, hc2]
    have lq : q.reverse.length = s'.length := by simp [l1, l2, lenQ]
    by_cases e1 : s' = q.reverse
    · by_cases e2 : r = t
      · by_cases e3 : p = u
        · subst e1 e2 e3; simp
        · have : ¬ (s' ++ t ++ u = q.reverse ++ (r ++ p)) := fun h => e3 (by
            rw [List.append_assoc] at h
            exact ((List.append_inj ((List.append_inj h lq.symm).2) (by rw [l3, l5])).2).symm)
          simp only [this, ↓reduceIte]; simp [e1, e2, e3]
      · have : ¬ (s' ++ t ++ u = q.reverse ++ (r ++ p)) := fun h => e2 (by
          rw [List.append_assoc] at h
          exact ((List.append_inj ((List.append_inj h lq.symm).2) (by rw [l3, l5])).1).symm)
        simp only [this, ↓reduceIte]; simp [e1, e2]
    · have : ¬ (s' ++ t ++ u = q.reverse ++ (r ++ p)) := fun h => e1 (by
        rw [List.append_assoc] at h
        exact (List.append_inj h lq.symm).1)
      simp only [this, ↓reduceIte]; simp [e1])
  -- the whole composite
  have total := wdenotes_comp innerB outerB fitM
  refine total.congr_valid (fun a h => absurd h List.not_mem_nil) (fitR.append fitP) fun o i ho hi => ?_
  rw [valid_nil_iff] at hi
  subst hi
  obtain ⟨r,p,rfl,hr,hp⟩ := valid_append_iff.mp ho
  have l5 := hr.length; have l6 := hp.length
  rw [show (Q ++ (P ++ R)) ++ P = Q ++ ((P ++ R) ++ P) by simp, sumOver_append_word]
  rw [List.drop_left' l5, List.take_left' l5]
  have hrev : ∀ x, Valid D Q x → Valid D P x.reverse := fun x hx => by
    have := valid_reverse hx
    rwa [hPQ'] at this
  refine (sumOver_congr D Q (g := fun x => (if p = x.reverse then (1 : K) else 0) * F (x.reverse ++ r))
    fun x hx => ?_).trans ?_
  · have lx := hx.length
    simp only [List.drop_left' lx, List.take_left' lx]
    have vy : Valid D (P ++ R ++ P) (x.reverse ++ (r ++ p)) := by
      rw [← List.append_assoc]; exact List.rel_append (List.rel_append (hrev x hx) hr) hp
    refine (sumOver_congr D (P ++ R ++ P) (g := fun x' => (if x.reverse ++ (r ++ p) = x' then (1 : K) else 0) *
      (if (x ++ x').drop (Q.length + (P.length + R.length)) = x.reverse then
        F (x'.take (P.length + R.length)) else 0)) fun x' _ => ?_).trans ?_
    · by_cases h : x' = x.reverse ++ (r ++ p)
      · subst h; simp
      · simp [h, Ne.symm h]
    · rw [MagicBlocks.sumOver_delta D (P ++ R ++ P) _ vy]
      have lrx : x.reverse.length = P.length := by simp [lx, lenQ]
      have d1 : (x ++ (x.reverse ++ (r ++ p))).drop (Q.length + (P.length + R.length)) = p := by
        rw [show Q.length + (P.length + R.length) = (x ++ x.reverse ++ r).length by simp [lx, lenQ, l5]]
        rw [show x ++ (x.reverse ++ (r ++ p)) = (x ++ x.reverse ++ r) ++ p by simp, List.drop_left' rfl]
      have t1 : (x.reverse ++ (r ++ p)).take (P.length + R.length) = x.reverse ++ r := by
        rw [show P.length + R.length = (x.reverse ++ r).length by simp [lrx, l5], ← List.append_assoc,
          List.take_left' rfl]
      rw [d1, t1]
      by_cases h : p = x.reverse
      · simp [h]
      · simp [h]
  · rw [show Q = WordNode.dualWord P from hQP, sumOver_dual_delta D P p hp (fun x => F (x.reverse ++ r))]
    simp


/-- **The rotated state** (Section 14): with genuine cups and caps, the snake turns the state `F` of
`P R` into the state of `R P` reading `F` at the rotated index list. -/
theorem wdenotes_rotateExpr (turns : GenuineTurns dim mat X D) (w : ℕ × Bool) {c idRest : CExpr S}
    {R : Word} {F : List ℕ → K}
    (fitP : Fits dim X.letterOf D (portWordAt ws w)) (fitQ : Fits dim X.letterOf D (portWordAt ws (w.1,!w.2)))
    (fitR : Fits dim X.letterOf D R)
    (hc : WDenotes dim mat X ws c [] (portWordAt ws w ++ R) fun o _ => F o)
    (hid : WDenotes dim mat X ws idRest R R fun o i => if o = i then 1 else 0) :
    WDenotes dim mat X ws (rotateExpr w c idRest) [] (R ++ portWordAt ws w)
      fun o _ => F (o.drop R.length ++ o.take R.length) := by
  have hQP : portWordAt ws (w.1,!w.2) = WordNode.dualWord (portWordAt ws w) := by
    obtain ⟨a,b⟩ := w; exact portWordAt_flip ws a b
  have hPQ : WordNode.dualWord (portWordAt ws (w.1,!w.2)) = portWordAt ws w := by rw [hQP, dualWord_dualWord]
  have cupQ := (wdenotes_cup turns (ws := ws) (w.1,!w.2) fitQ).cast rfl (by rw [hPQ])
  have capP := (wdenotes_cap turns (ws := ws) w fitP).cast (by rw [← hQP]) rfl
  exact wdenotes_snake hQP fitP fitQ fitR cupQ capP (wdenotes_identity _) (wdenotes_identity _) hid hc

end SymPlGH.Record.Direct
