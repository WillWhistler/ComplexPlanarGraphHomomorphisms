module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeClippedRails

/-!
# Original directed attachments of the initial native network

Read each wire's actual exterior origin and auxiliary endpoint
from the socket equivalence of the original occurrence graph.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
  (success : (numberedCheckerboardProgram.run
    (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
  (seed : PublicBlackDart input)

set_option quotPrecheck false
local notation "G" => checkerboardNativeRailSkeleton input success seed
local notation "Ends" => checkerboardNativeSocketEnds input success seed
local notation "Wire" => CheckerboardNativeWire input success

/-- Every directed wire starts at an exterior site, with either
its signed arm socket or its singleton host socket. -/
theorem checkerboardNativeRailSkeleton_src_site (w : Wire) : ∃ v, (G).src w = .inl v := by
  obtain ⟨⟨v,p⟩,found⟩ := (Ends).surjective (w,false)
  rcases v with site | aux
  · refine ⟨site,?_⟩
    change ((Ends).symm (w,false)).1 = _
    rw [← found,Equiv.symm_apply_apply]
  · have direction : true = false := congrArg Prod.snd found
    exact (Bool.false_ne_true direction.symm).elim

/-- The true half of either original signed strip is on its
own actual square site. -/
theorem checkerboardNativeSignedRail_dst (e : PublicNegativeEdge input success × Bool) :
    (G).dst (.inl e) = .inr (.inl e.1) := by
  let site : CheckerboardNativeCoupon input success seed := .inr (.inl e.1)
  have endName : (Ends) ⟨site,e.2⟩ = (.inl e,true) := by
    rcases e with ⟨e,b⟩
    exact Prod.ext (checkerboardNativeSocketEnds_wire input success seed site b) rfl
  change ((Ends).symm (.inl e,true)).1 = site
  rw [← endName,Equiv.symm_apply_apply]

/-- Each original single physical rail ends at its own black
trace, including the opened trace at the selected seed. -/
theorem checkerboardNativeHostRail_dst_face (h : PublicBlackDart input × Fin 2) :
    ∃ f, (G).dst (.inr h) = .inr (.inr f) := by
  obtain ⟨⟨v,p⟩,found⟩ := (Ends).surjective (.inr h,true)
  rcases v with site | (e|f)
  · have direction : false = true := congrArg Prod.snd found
    exact (Bool.false_ne_true direction).elim
  · have named := (checkerboardNativeSocketEnds_wire input success seed (.inr (.inl e)) p).symm.trans
      (congrArg Prod.fst found)
    change (Sum.inl (e,p) : Wire) = .inr h at named
    exact (Sum.inl_ne_inr named).elim
  · refine ⟨f,?_⟩
    change ((Ends).symm (.inr h,true)).1 = _
    rw [← found,Equiv.symm_apply_apply]

end SymPlGH.Record
