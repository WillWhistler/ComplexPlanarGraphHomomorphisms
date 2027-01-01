module

public import SymPlGH.Decision.Even.OpenClass
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# The open class is a planar class

See Section 14. The unit, rotation, juxtaposition and the cap
of two adjacent ends of one ribbon preserve `OpenClass` (`openPlanarClass`), with the summation of a
ribbon over the assignments of its word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner PlaneMaps

variable {dim : ℕ → ℕ} {K : Type} [CommRing K] {S : PlaneMaps dim K} {word : ℕ → Word} {X : Word}

section Local

variable {w w' : List (ℕ × Bool)}

/-- Validity on a port list is invariant under moving the last port to the front. -/
theorem validOn_rotate {c : ℕ → List ℕ} {p : ℕ × Bool} (h : ValidOn dim word c (w ++ [p])) :
    ValidOn dim word c (p :: w) :=
  fun r hr => h r (by simp only [List.mem_append, List.mem_singleton]; exact (List.mem_cons.mp hr).symm)

/-- A constant factor on the right moves out of a sum over assignments. -/
theorem sumOver_mul_right' (W : Word) (f : List ℕ → K) (a : K) :
    sumOver dim W (fun l => f l * a) = sumOver dim W f * a :=
  SymPlGH.Record.Direct.sumOver_mul_right W f a

end Local

/-- A valid index of a word has its length. -/
theorem vlen {W : Word} {l : List ℕ} (h : Valid dim W l) : l.length = W.length := h.length_eq.symm

/-! ## Unit and rotation -/

/-- The constant functional `1` on no ports is an open class. -/
theorem OpenClass.unit : OpenClass S word X [] fun _ => 1 :=
  ⟨fun _ _ _ => rfl, Or.inl ⟨fun _ => 1, S.unit, fun _ _ _ => rfl⟩⟩

/-- Open classes are closed under rotating the first port to the end. -/
theorem OpenClass.rotate (p : ℕ × Bool) (w : List (ℕ × Bool)) (F : (ℕ → List ℕ) → (List ℕ → K) → K)
    (h : OpenClass S word X (p :: w) F) : OpenClass S word X (w ++ [p]) F := by
  obtain ⟨hloc, ⟨t, ht, hF⟩ | ⟨Z, u, hu, hF⟩ | hj⟩ := h
  all_goals refine ⟨fun c c' hc => hloc c c' fun q hq => hc q (by
    simp only [List.mem_append, List.mem_singleton]; exact (List.mem_cons.mp hq).symm), ?_⟩
  · refine Or.inl ⟨_, S.cast (S.rot (u := portWord word p) (v := portsWord word w) (S.cast ht (by simp)))
      (by simp), fun c hc Ψ => ?_⟩
    have hc' := validOn_rotate hc
    rw [hF c hc' Ψ]
    have hl := length_portsColour dim word ((validOn_append.mp hc).1)
    simp only [portsColour_append', portsColour_cons', portsColour_nil', List.append_nil]
    rw [List.drop_left' hl, List.take_left' hl]
  · refine Or.inr (Or.inl ⟨Z ++ portWord word p,
      insertF (X ++ Z ++ portWord word p ++ portsWord word w).length
        (portWord word p ++ WordNode.dualWord (portWord word p)).length u
        (fun l => if l.drop (portWord word p).length = (l.take (portWord word p).length).reverse
          then 1 else 0),
      S.cast (S.insert' (V := WordNode.dualWord Z) (S.cast hu (by simp)) (S.cup (portWord word p)))
        (by simp), fun c hc Ψ => ?_⟩)
    have hc' := validOn_rotate hc
    have vw := valid_portsColour ((validOn_append.mp hc).1)
    have vp := valid_portColour (hc p (by simp))
    rw [hF c hc' Ψ]
    refine sumOver_congr dim X fun x vx => ?_
    first | refine congrArg (HMul.hMul _) ?_ | congr 1
    rw [sumOver_append_words]
    refine sumOver_congr dim Z fun z vz => ?_
    rw [show x ++ z ++ portsColour c (p :: w) ++ z.reverse =
      x ++ z ++ portColour c p ++ portsColour c w ++ z.reverse by simp]
    rw [← MagicBlocks.sumOver_delta dim (portWord word p) (portColour c p) vp
      (fun a => u (x ++ z ++ a ++ portsColour c w ++ z.reverse))]
    refine sumOver_congr dim (portWord word p) fun a va => ?_
    have e : x ++ (z ++ a) ++ portsColour c (w ++ [p]) ++ (z ++ a).reverse =
        (x ++ z ++ a ++ portsColour c w) ++ (portColour c p ++ a.reverse) ++ z.reverse := by
      simp [List.append_assoc]
    rw [e, insertF_apply _ _ _ _ _ (by simp [(vlen vx), (vlen vz), (vlen va), (vlen vw)])
      (by simp [(vlen vp), (vlen va), WordNode.dualWord])]
    have hpl : (portColour c p).length = (portWord word p).length := (vlen vp)
    rw [List.drop_left' hpl, List.take_left' hpl]
    simp only [List.append_assoc]
    by_cases hap : portColour c p = a
    · subst hap; simp
    · have : ¬a.reverse = (portColour c p).reverse := fun h' => hap (List.reverse_injective h').symm
      simp [hap, this]
  · obtain ⟨d, hd, hF⟩ := hj
    exact Or.inr (Or.inr ⟨d, hd, fun c hc => hF c (validOn_rotate hc)⟩)

/-! ## Juxtaposition -/

/-- Homogeneity of degree `d` in `Ψ` at the valid assignments of a word of ports. -/
def OpenHom (dim : ℕ → ℕ) (word : ℕ → Word) (w : List (ℕ × Bool))
    (F : (ℕ → List ℕ) → (List ℕ → K) → K) (d : ℕ) : Prop :=
  ∀ c, ValidOn dim word c w → ∀ (s : K) Ψ, F c (s • Ψ) = s ^ d * F c Ψ

/-- A function of the port colours alone is homogeneous of degree zero. -/
theorem openHom_zero {w : List (ℕ × Bool)} {F : (ℕ → List ℕ) → (List ℕ → K) → K} {t : List ℕ → K}
    (hF : ∀ c, ValidOn dim word c w → ∀ Ψ, F c Ψ = t (portsColour c w)) : OpenHom dim word w F 0 :=
  fun c hc s Ψ => by rw [hF c hc, hF c hc]; simp

/-- A function linear in the state is homogeneous of degree one. -/
theorem openHom_one {w : List (ℕ × Bool)} {F : (ℕ → List ℕ) → (List ℕ → K) → K} {Z : Word}
    {u : List ℕ → K}
    (hF : ∀ c, ValidOn dim word c w → ∀ Ψ, F c Ψ =
      sumOver dim X fun x => Ψ x * sumOver dim Z fun z => u (x ++ z ++ portsColour c w ++ z.reverse)) :
    OpenHom dim word w F 1 :=
  fun c hc s Ψ => by rw [hF c hc, hF c hc, sumOver_smul_weight, pow_one]

/-- The product of local states on two port lists is a local state on their append. -/
theorem localState_mul {w w' : List (ℕ × Bool)} {F G : (ℕ → List ℕ) → (List ℕ → K) → K}
    (hF : LocalState Prod.fst w F) (hG : LocalState Prod.fst w' G) :
    LocalState Prod.fst (w ++ w') fun c => F c * G c := fun c c' h => by
  show F c * G c = F c' * G c'
  rw [hF c c' fun p hp => h p (List.mem_append_left _ hp), hG c c' fun p hp => h p (List.mem_append_right _ hp)]

/-- A product of local states of total degree at least two lies in the open class. -/
theorem OpenClass.of_hom {w w' : List (ℕ × Bool)} {F G : (ℕ → List ℕ) → (List ℕ → K) → K}
    (hF : LocalState Prod.fst w F) (hG : LocalState Prod.fst w' G) {dF dG : ℕ}
    (hdF : OpenHom dim word w F dF) (hdG : OpenHom dim word w' G dG) (h2 : 2 ≤ dF + dG) :
    OpenClass S word X (w ++ w') fun c => F c * G c :=
  ⟨localState_mul hF hG, Or.inr (Or.inr ⟨dF + dG, h2, fun c hc s Ψ => by
    obtain ⟨h1, h1'⟩ := validOn_append.mp hc
    simp only [Pi.mul_apply]
    rw [hdF c h1, hdG c h1', pow_add]; ring⟩)⟩

/-- Open classes are closed under juxtaposition, with the product functional. -/
theorem OpenClass.tensor (w w' : List (ℕ × Bool)) (F G : (ℕ → List ℕ) → (List ℕ → K) → K)
    (hF : OpenClass S word X w F) (hG : OpenClass S word X w' G) :
    OpenClass S word X (w ++ w') fun c => F c * G c := by
  obtain ⟨hlF, ⟨t, ht, hF0⟩ | ⟨Z, u, hu, hF1⟩ | ⟨dF, hdF2, hdF⟩⟩ := hF <;>
  obtain ⟨hlG, ⟨t', ht', hG0⟩ | ⟨Z', u', hu', hG1⟩ | ⟨dG, hdG2, hdG⟩⟩ := hG
  · refine ⟨localState_mul hlF hlG, Or.inl ⟨_, S.cast (S.juxt ht ht') (by simp), fun c hc Ψ => ?_⟩⟩
    obtain ⟨h1, h1'⟩ := validOn_append.mp hc
    have hl := length_portsColour dim word h1
    simp only [Pi.mul_apply, portsColour_append']
    rw [hF0 c h1, hG0 c h1', List.take_left' hl, List.drop_left' hl]
  · refine ⟨localState_mul hlF hlG, Or.inr (Or.inl ⟨Z', insertF (X ++ Z').length (portsWord word w).length u' t,
      S.cast (S.insert' (U := X ++ Z') (V := portsWord word w' ++ WordNode.dualWord Z') (S.cast hu' (by simp)) ht)
        (by simp), fun c hc Ψ => ?_⟩)⟩
    obtain ⟨h1, h1'⟩ := validOn_append.mp hc
    have vw := valid_portsColour h1
    simp only [Pi.mul_apply]
    rw [hF0 c h1, hG1 c h1' Ψ, ← sumOver_mul_left]
    refine sumOver_congr dim X fun x vx => ?_
    rw [mul_left_comm, ← sumOver_mul_left]
    congr 1
    refine sumOver_congr dim Z' fun z vz => ?_
    rw [show x ++ z ++ portsColour c (w ++ w') ++ z.reverse =
      (x ++ z) ++ portsColour c w ++ (portsColour c w' ++ z.reverse) by simp,
      insertF_apply _ _ _ _ _ (by simp [vlen vx, vlen vz]) (vlen vw)]
    simp only [List.append_assoc]; exact mul_comm _ _
  · exact OpenClass.of_hom hlF hlG (openHom_zero hF0) hdG (by omega)
  · refine ⟨localState_mul hlF hlG, Or.inr (Or.inl ⟨Z,
      insertF (X ++ Z ++ portsWord word w).length (portsWord word w').length u t',
      S.cast (S.insert' (U := X ++ Z ++ portsWord word w) (V := WordNode.dualWord Z) (S.cast hu (by simp)) ht')
        (by simp), fun c hc Ψ => ?_⟩)⟩
    obtain ⟨h1, h1'⟩ := validOn_append.mp hc
    have vw := valid_portsColour h1
    have vw' := valid_portsColour h1'
    simp only [Pi.mul_apply]
    rw [hF1 c h1 Ψ, hG0 c h1', ← sumOver_mul_right']
    refine sumOver_congr dim X fun x vx => ?_
    rw [mul_assoc, ← sumOver_mul_right']
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    refine sumOver_congr dim Z fun z vz => ?_
    rw [show x ++ z ++ portsColour c (w ++ w') ++ z.reverse =
      (x ++ z ++ portsColour c w) ++ portsColour c w' ++ z.reverse by simp,
      insertF_apply _ _ _ _ _ (by simp [vlen vx, vlen vz, vlen vw]) (vlen vw')]
  · exact OpenClass.of_hom hlF hlG (openHom_one hF1) (openHom_one hG1) le_rfl
  · exact OpenClass.of_hom hlF hlG (openHom_one hF1) hdG (by omega)
  · exact OpenClass.of_hom hlF hlG hdF (openHom_zero hG0) (by omega)
  · exact OpenClass.of_hom hlF hlG hdF (openHom_one hG1) (by omega)
  · exact OpenClass.of_hom hlF hlG hdF hdG (by omega)

/-! ## The cap of two adjacent ends of a ribbon -/

/-- The linear sum over a word applied to a state is the sum of the applications. -/
theorem sumOverLinear_apply' (W : Word) (g : List ℕ → (List ℕ → K) → K) (Ψ : List ℕ → K) :
    sumOverLinear dim W g Ψ = sumOver dim W fun l => g l Ψ :=
  sumOver_apply dim W g Ψ

section Cap

variable {w w' : List (ℕ × Bool)} {p : ℕ × Bool}

/-- A port away from an appended list is away from the first part. -/
theorem not_mem_left (away : p.1 ∉ (w ++ w').map Prod.fst) : p.1 ∉ w.map Prod.fst :=
  fun h => away (by rw [List.map_append]; exact List.mem_append_left _ h)

/-- A port away from an appended list is away from the second part. -/
theorem not_mem_right (away : p.1 ∉ (w ++ w').map Prod.fst) : p.1 ∉ w'.map Prod.fst :=
  fun h => away (by rw [List.map_append]; exact List.mem_append_right _ h)

/-- Setting a fresh port to a valid index keeps validity on the list with the capped pair inserted. -/
theorem validOn_update {c : ℕ → List ℕ} {l : List ℕ} (away : p.1 ∉ (w ++ w').map Prod.fst)
    (hc : ValidOn dim word c (w ++ w')) (hl : Valid dim (word p.1) l) :
    ValidOn dim word (Function.update c p.1 l) (w ++ p :: (p.1, !p.2) :: w') := by
  intro r hr
  by_cases hr1 : r.1 = p.1
  · rw [hr1, Function.update_self]; exact hl
  · rw [Function.update_of_ne hr1]
    refine hc r ?_
    simp only [List.mem_append, List.mem_cons] at hr ⊢
    rcases hr with hr | rfl | rfl | hr
    · exact Or.inl hr
    · exact absurd rfl hr1
    · exact absurd rfl hr1
    · exact Or.inr hr

/-- The colours of the list with the capped pair split around the pair. -/
theorem portsColour_update_cap {c : ℕ → List ℕ} (l : List ℕ) (away : p.1 ∉ (w ++ w').map Prod.fst) :
    portsColour (Function.update c p.1 l) (w ++ p :: (p.1, !p.2) :: w') =
      portsColour c w ++ ((portColour (Function.update c p.1 l) p ++
        portColour (Function.update c p.1 l) (p.1, !p.2)) ++ portsColour c w') := by
  simp only [portsColour_append', portsColour_cons', portsColour_update l (not_mem_left away),
    portsColour_update l (not_mem_right away), List.append_assoc]

/-- Capping two adjacent ends of a local state gives a local state on the remaining ports. -/
theorem localState_cap {F : (ℕ → List ℕ) → (List ℕ → K) → K}
    (hF : LocalState Prod.fst (w ++ p :: (p.1, !p.2) :: w') F) :
    LocalState Prod.fst (w ++ w') fun c => sumOverLinear dim (word p.1) fun x => F (Function.update c p.1 x) := by
  intro c c' hcc
  show sumOverLinear dim (word p.1) (fun x => F (Function.update c p.1 x)) =
    sumOverLinear dim (word p.1) (fun x => F (Function.update c' p.1 x))
  congr 1; funext x
  refine hF _ _ fun r hr => ?_
  by_cases hr1 : r.1 = p.1
  · simp only [hr1, Function.update_self]
  · simp only [Function.update_of_ne hr1]
    refine hcc r ?_
    simp only [List.mem_append, List.mem_cons] at hr ⊢
    rcases hr with hr | rfl | rfl | hr
    · exact Or.inl hr
    · exact absurd rfl hr1
    · exact absurd rfl hr1
    · exact Or.inr hr

end Cap

/-- Open classes are closed under capping two paired ports of a ribbon. -/
theorem OpenClass.cap (ribbons : List ℕ) (w w' : List (ℕ × Bool)) (p q : ℕ × Bool)
    (F : (ℕ → List ℕ) → (List ℕ → K) → K) (hpq : RibbonPaired ribbons p q)
    (away : p.1 ∉ (w ++ w').map Prod.fst) (h : OpenClass S word X (w ++ p :: q :: w') F) :
    OpenClass S word X (w ++ w') fun c => sumOverLinear dim (word p.1) fun x => F (Function.update c p.1 x) := by
  obtain ⟨hq1, hq2, -⟩ := hpq
  have hq : q = (p.1, !p.2) := Prod.ext hq1.symm hq2
  subst hq
  obtain ⟨hloc, ⟨t, ht, hF⟩ | ⟨Z, u, hu, hF⟩ | ⟨d, hd, hF⟩⟩ := h
  · refine ⟨localState_cap hloc, Or.inl ⟨_, S.cast (S.cap (u := portsWord word w) (Y := portWord word p)
      (v := portsWord word w') (S.cast ht (by simp [portWord_paired]))) (by simp), fun c hc Ψ => ?_⟩⟩
    have hl := length_portsColour dim word (validOn_append.mp hc).1
    dsimp only
    rw [sumOverLinear_apply']
    calc sumOver dim (word p.1) (fun l => F (Function.update c p.1 l) Ψ)
        = sumOver dim (word p.1) (fun l => (fun m => t (portsColour c w ++ (m ++ portsColour c w')))
            (portColour (Function.update c p.1 l) p ++ portColour (Function.update c p.1 l) (p.1, !p.2))) :=
          sumOver_congr dim _ fun l vl => by
            rw [hF _ (validOn_update away hc vl), portsColour_update_cap l away]
      _ = sumOver dim (portWord word p) (fun a => t (portsColour c w ++ ((a ++ a.reverse) ++ portsColour c w'))) :=
          sumOver_paired (dim := dim) (word := word) c p (fun m => t (portsColour c w ++ (m ++ portsColour c w')))
      _ = _ := by
          simp only [portsColour_append']
          rw [List.take_left' hl, List.drop_left' hl]
          simp only [List.append_assoc]
  · refine ⟨localState_cap hloc, Or.inr (Or.inl ⟨Z, _,
      S.cast (S.cap (u := X ++ Z ++ portsWord word w) (Y := portWord word p)
        (v := portsWord word w' ++ WordNode.dualWord Z) (S.cast hu (by simp [portWord_paired]))) (by simp),
      fun c hc Ψ => ?_⟩)⟩
    have vw := valid_portsColour (validOn_append.mp hc).1
    dsimp only
    rw [sumOverLinear_apply']
    calc sumOver dim (word p.1) (fun l => F (Function.update c p.1 l) Ψ)
        = sumOver dim (word p.1) (fun l => (fun m => sumOver dim X fun x => Ψ x * sumOver dim Z fun z =>
              u (x ++ z ++ (portsColour c w ++ (m ++ portsColour c w')) ++ z.reverse))
            (portColour (Function.update c p.1 l) p ++ portColour (Function.update c p.1 l) (p.1, !p.2))) :=
          sumOver_congr dim _ fun l vl => by
            rw [hF _ (validOn_update away hc vl), portsColour_update_cap l away]
      _ = sumOver dim (portWord word p) (fun a => sumOver dim X fun x => Ψ x * sumOver dim Z fun z =>
              u (x ++ z ++ (portsColour c w ++ ((a ++ a.reverse) ++ portsColour c w')) ++ z.reverse)) :=
          sumOver_paired (dim := dim) (word := word) c p (fun m => sumOver dim X fun x => Ψ x *
            sumOver dim Z fun z => u (x ++ z ++ (portsColour c w ++ (m ++ portsColour c w')) ++ z.reverse))
      _ = _ := by
          rw [sumOver_swap3]
          refine sumOver_congr dim X fun x vx => ?_
          first | refine congrArg (HMul.hMul _) ?_ | congr 1
          refine sumOver_congr dim Z fun z vz => ?_
          have hn : (x ++ z ++ portsColour c w).length = (X ++ Z ++ portsWord word w).length := by
            simp [vlen vx, vlen vz, vlen vw]
          rw [show x ++ z ++ portsColour c (w ++ w') ++ z.reverse =
            (x ++ z ++ portsColour c w) ++ (portsColour c w' ++ z.reverse) by simp,
            List.take_left' hn, List.drop_left' hn]
          simp only [List.append_assoc]
  · refine ⟨localState_cap hloc, Or.inr (Or.inr ⟨d, hd, fun c hc s Ψ => ?_⟩)⟩
    dsimp only
    rw [sumOverLinear_apply', sumOverLinear_apply', ← sumOver_mul_left]
    exact sumOver_congr dim _ fun l vl => hF _ (validOn_update away hc vl) s Ψ

/-- **The open class is a planar class** (Theorem 42.1, planar composition): the two ends of a
ribbon are paired when they carry opposite orientations, and a cap sums the ribbon over the
assignments of its word. -/
theorem openPlanarClass (ribbons : List ℕ) :
    PlanarClass (fun e => sumOverLinear dim (word e)) Prod.fst (RibbonPaired ribbons) (OpenClass S word X) where
  isLocal _ _ h := h.1
  unit := OpenClass.unit
  rotate := OpenClass.rotate
  tensor := OpenClass.tensor
  cap w w' p q f hpq away h := OpenClass.cap ribbons w w' p q f hpq away h

end SymPlGH.Decision.Even
