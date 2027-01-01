module

public import SymPlGH.Even.Direct.White.WhitePetalConnect

/-!
# The chain of strips of the loop of the petal

See Lemma 14.11.
After the loop passage (`petalConnect`) the strand of the loop runs from a leg of the hub COPY node (`petalLoopLeg`)
along a chain of strips (`petalLoopLinks`) to the leg of the fused corner: the strip of the cleared stem of `P_j` on the
leg of `P_i` (when that stem carried strips; the cleared stem crosses the legs in the reverse of their order at the
node, the leg of `P_i` first), the strips of the stem of `P_i`, and the strip of the pass of `F`. The nodes written by
the loop passage are this chain and the rest (`petalLoopNodes_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The leg of the hub COPY node from which the loop leaves: the root of `P_i`, or its new leg after the clearing of the
stem of `P_j` when that stem carried strips. -/
def petalLoopLeg (rx : ℕ) (Lb : List StripLink) (tb : List (ℕ × ℕ × ℕ)) : ℕ :=
  if Lb = [] then rx else (tb.map (·.2.1)).getLastD rx

/-- The chain of strips of the loop from its leg at the hub (Lemma 14.11). -/
def petalLoopLinks (rx : ℕ) (Lx : List StripLink) (fs : List FringeLeaf) (Lb : List StripLink)
    (tb : List (ℕ × ℕ × ℕ)) (g B B' Bc : ℕ) : List StripLink :=
  (if Lb = [] then [] else [(Bc,(tb.map (·.2.2)).headD Bc,rx,false)]) ++ passLinks fs Lx g B B'

/-- The nodes written by the loop passage besides the chain of the loop. -/
def petalLoopRest (m : Macro) (s : Bool) (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ) (fs : List FringeLeaf) (bx : ℕ)
    (rb : ℕ) (Ob : List ℕ) (Lb : List StripLink) (hb : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ) (tb : List (ℕ × ℕ × ℕ))
    (Bc Bc' e₀ : ℕ) : List MacroVertex :=
  T.passExtra m σ fs ax hx B B' e₀ ++
    (if Lb = [] then [] else
      [bundleNode e₀ ((T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).crossAt (chainCross Lb)) Bc'
          (chainCross Lb),
        unbundleNode e₀ ((T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).crossAt (chainCross Lb)) Bc
          (chainPartner Lb) (chainCross Lb)] ++
      stripChain (T.strip s) ((tb.map (·.2.2)).headD Bc) (revChain tb).tail) ++
    [copyNode T.L (linkEnd rx (passLinks fs Lx g B B') :: linkEnd rb Lb :: clearOthers Lb Ob tb),
      cornerNode (T.L.corner s) (linkEnd rb Lb) (passIn fs ax hx) hb]

/-- The first strip of a chain moved through the legs in reverse order sits on the last leg. -/
theorem revChain_eq_cons (tb : List (ℕ × ℕ × ℕ)) (rx : ℕ) (Ob₁ : List ℕ) (tbO : tb.map (·.1) = Ob₁ ++ [rx])
    (d d' : ℕ) :
    revChain tb = (rx,(tb.map (·.2.1)).getLastD d,(tb.map (·.2.2)).headD d') :: (revChain tb).tail := by
  obtain ⟨t₀,tb',rfl⟩ : ∃ t₀ tb', tb = t₀ :: tb' := by
    cases tb with
    | nil => simp at tbO
    | cons t₀ tb' => exact ⟨t₀,tb',rfl⟩
  obtain ⟨init,tl,eq⟩ : ∃ init tl, t₀ :: tb' = init ++ [tl] :=
    ⟨(t₀ :: tb').dropLast,(t₀ :: tb').getLast (List.cons_ne_nil _ _),
      (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
  have hl : tl.1 = rx := by
    rw [eq,List.map_append] at tbO
    simpa using (List.append_inj' tbO rfl).2
  have h₁ : ((t₀ :: tb').map (·.1)).reverse = tl.1 :: (init.map (·.1)).reverse := by rw [eq]; simp
  have h₂ : ((t₀ :: tb').map (·.2.1)).reverse = tl.2.1 :: (init.map (·.2.1)).reverse := by rw [eq]; simp
  have h₃ : (t₀ :: tb').map (·.2.2) = t₀.2.2 :: tb'.map (·.2.2) := rfl
  have key : revChain (t₀ :: tb') = (tl.1,tl.2.1,t₀.2.2) ::
      ((init.map (·.1)).reverse.zip ((init.map (·.2.1)).reverse.zip (tb'.map (·.2.2)))) := by
    unfold revChain
    rw [h₁,h₂,h₃]
    rfl
  have last : ((t₀ :: tb').map (·.2.1)).getLastD d = tl.2.1 := by rw [eq]; simp
  rw [key,hl,last]
  rfl

/-- **The nodes of the loop passage are the chain of the loop and the rest** (Lemma 14.11): when the
loop is not bare and
the root of `P_i` is the last leg of the hub COPY node read from the root of `P_j`. -/
theorem petalLoopNodes_perm (m : Macro) (s : Bool) (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ) (fs : List FringeLeaf)
    (bx rb : ℕ) (Ob₁ : List ℕ) (Lb : List StripLink) (hb : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ) (tb : List (ℕ × ℕ × ℕ))
    (Bc Bc' e₀ : ℕ) (notBare : ¬ PetalBare fs Lx Lb) (tbO : tb.map (·.1) = Ob₁ ++ [rx]) :
    (T.petalLoopNodes m s rx Lx ax hx fs bx rb (Ob₁ ++ [rx]) Lb hb σ g B B' tb Bc Bc' e₀).Perm
      (linkNodes (T.strip s) (petalLoopLeg rx Lb tb) (petalLoopLinks rx Lx fs Lb tb g B B' Bc) ++
        T.petalLoopRest m s rx Lx ax hx fs bx rb (Ob₁ ++ [rx]) Lb hb σ g B B' tb Bc Bc' e₀) := by
  unfold petalLoopNodes petalLoopRest petalLoopLeg petalLoopLinks
  simp only [notBare,↓reduceIte]
  by_cases hLb : Lb = []
  · simp only [hLb,↓reduceIte,clearExtra,List.nil_append,List.append_nil]
    rw [linkNodes_passLinks]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append]
    omega
  · simp only [hLb,↓reduceIte,clearExtra]
    rw [revChain_eq_cons tb rx Ob₁ tbO rx Bc]
    simp only [stripChain,List.singleton_append,linkNodes,Bool.false_eq_true,↓reduceIte,linkNodes_passLinks,
      List.tail_cons]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega

end ReplayTable

end SymPlGH.Record.Direct
