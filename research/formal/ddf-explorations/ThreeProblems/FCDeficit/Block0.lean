import FCDeficit.Dispatch

/-! Kernel replay of normalized pair indices from 0 through 1023. -/

namespace ThreeProblems.FCDeficit.Block0

open Dispatch
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem r0 : window 0 1 = true := first_checked

private theorem r1 : window 1 3 = true := by decide +kernel

private theorem r4 : window 4 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5 : window 5 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r6 : window 6 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7 : window 7 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r8 : window 8 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r9 : window 9 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r10 : window 10 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r11 : window 11 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r12 : window 12 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r13 : window 13 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r14 : window 14 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r15 : window 15 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r16 : window 16 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r17 : window 17 4 = true := by decide +kernel

private theorem r21 : window 21 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r22 : window 22 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r23 : window 23 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r24 : window 24 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,3,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r25 : window 25 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,3,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r26 : window 26 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,2,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r27 : window 27 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,2,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r28 : window 28 17 = true := by decide +kernel

private theorem r45 : window 45 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,1,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r46 : window 46 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,1,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r47 : window 47 17 = true := by decide +kernel

private theorem r64 : window 64 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,0,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r65 : window 65 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r66 : window 66 3 = true := by decide +kernel

private theorem r69 : window 69 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r70 : window 70 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r71 : window 71 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r72 : window 72 2 = true := by decide +kernel

private theorem r74 : window 74 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r75 : window 75 32 = true := by decide +kernel

private theorem r107 : window 107 32 = true := by decide +kernel

private theorem r139 : window 139 32 = true := by decide +kernel

private theorem r171 : window 171 32 = true := by decide +kernel

private theorem r203 : window 203 29 = true := by decide +kernel

private theorem r232 : window 232 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,0,2,2,3,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r233 : window 233 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,1,1,2,3,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r234 : window 234 32 = true := by decide +kernel

private theorem r266 : window 266 23 = true := by decide +kernel

private theorem r289 : window 289 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r290 : window 290 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r291 : window 291 1 = true := by decide +kernel

private theorem r292 : window 292 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r293 : window 293 32 = true := by decide +kernel

private theorem r325 : window 325 8 = true := by decide +kernel

private theorem r333 : window 333 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r334 : window 334 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,1,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r335 : window 335 3 = true := by decide +kernel

private theorem r338 : window 338 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r339 : window 339 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r340 : window 340 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r341 : window 341 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r342 : window 342 5 = true := by decide +kernel

private theorem r347 : window 347 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r348 : window 348 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r349 : window 349 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r350 : window 350 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r351 : window 351 32 = true := by decide +kernel

private theorem r383 : window 383 32 = true := by decide +kernel

private theorem r415 : window 415 32 = true := by decide +kernel

private theorem r447 : window 447 1 = true := by decide +kernel

private theorem r448 : window 448 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r449 : window 449 3 = true := by decide +kernel

private theorem r452 : window 452 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r453 : window 453 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r454 : window 454 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,0⟩) (by decide +kernel) (by decide +kernel))

private theorem r455 : window 455 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,0⟩) (by decide +kernel) (by decide +kernel))

private theorem r456 : window 456 32 = true := by decide +kernel

private theorem r488 : window 488 5 = true := by decide +kernel

private theorem r493 : window 493 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r494 : window 494 32 = true := by decide +kernel

private theorem r526 : window 526 24 = true := by decide +kernel

private theorem r550 : window 550 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r551 : window 551 4 = true := by decide +kernel

private theorem r555 : window 555 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r556 : window 556 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r557 : window 557 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r558 : window 558 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r559 : window 559 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r560 : window 560 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r561 : window 561 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r562 : window 562 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r563 : window 563 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r564 : window 564 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r565 : window 565 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r566 : window 566 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r567 : window 567 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r568 : window 568 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r569 : window 569 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r570 : window 570 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r571 : window 571 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r572 : window 572 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r573 : window 573 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r574 : window 574 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r575 : window 575 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,2,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r576 : window 576 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,2,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r577 : window 577 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,2,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r578 : window 578 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,2,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r579 : window 579 15 = true := by decide +kernel

private theorem r594 : window 594 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,2,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r595 : window 595 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,2,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r596 : window 596 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,2,0,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r597 : window 597 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,2,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r598 : window 598 4 = true := by decide +kernel

private theorem r602 : window 602 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r603 : window 603 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r604 : window 604 3 = true := by decide +kernel

private theorem r607 : window 607 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r608 : window 608 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r609 : window 609 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r610 : window 610 2 = true := by decide +kernel

private theorem r612 : window 612 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r613 : window 613 32 = true := by decide +kernel

private theorem r645 : window 645 32 = true := by decide +kernel

private theorem r677 : window 677 32 = true := by decide +kernel

private theorem r709 : window 709 32 = true := by decide +kernel

private theorem r741 : window 741 32 = true := by decide +kernel

private theorem r773 : window 773 11 = true := by decide +kernel

private theorem r784 : window 784 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r785 : window 785 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r786 : window 786 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r787 : window 787 2 = true := by decide +kernel

private theorem r789 : window 789 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,2,2,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r790 : window 790 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r791 : window 791 2 = true := by decide +kernel

private theorem r793 : window 793 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r794 : window 794 32 = true := by decide +kernel

private theorem r826 : window 826 32 = true := by decide +kernel

private theorem r858 : window 858 32 = true := by decide +kernel

private theorem r890 : window 890 14 = true := by decide +kernel

private theorem r904 : window 904 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r905 : window 905 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r906 : window 906 32 = true := by decide +kernel

private theorem r938 : window 938 32 = true := by decide +kernel

private theorem r970 : window 970 32 = true := by decide +kernel

private theorem r1002 : window 1002 22 = true := by decide +kernel

theorem checked : window 0 1024 = true :=
  (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r0 r1) (concat_windows r4 r5)) (concat_windows (concat_windows r6 r7) (concat_windows r8 r9))) (concat_windows (concat_windows (concat_windows r10 r11) (concat_windows r12 r13)) (concat_windows (concat_windows r14 r15) (concat_windows r16 (concat_windows r17 r21))))) (concat_windows (concat_windows (concat_windows (concat_windows r22 r23) (concat_windows r24 r25)) (concat_windows (concat_windows r26 r27) (concat_windows r28 (concat_windows r45 r46)))) (concat_windows (concat_windows (concat_windows r47 r64) (concat_windows r65 r66)) (concat_windows (concat_windows r69 r70) (concat_windows r71 (concat_windows r72 r74)))))) (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r75 r107) (concat_windows r139 r171)) (concat_windows (concat_windows r203 r232) (concat_windows r233 r234))) (concat_windows (concat_windows (concat_windows r266 r289) (concat_windows r290 r291)) (concat_windows (concat_windows r292 r293) (concat_windows r325 (concat_windows r333 r334))))) (concat_windows (concat_windows (concat_windows (concat_windows r335 r338) (concat_windows r339 r340)) (concat_windows (concat_windows r341 r342) (concat_windows r347 (concat_windows r348 r349)))) (concat_windows (concat_windows (concat_windows r350 r351) (concat_windows r383 r415)) (concat_windows (concat_windows r447 r448) (concat_windows r449 (concat_windows r452 r453))))))) (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r454 r455) (concat_windows r456 r488)) (concat_windows (concat_windows r493 r494) (concat_windows r526 r550))) (concat_windows (concat_windows (concat_windows r551 r555) (concat_windows r556 r557)) (concat_windows (concat_windows r558 r559) (concat_windows r560 (concat_windows r561 r562))))) (concat_windows (concat_windows (concat_windows (concat_windows r563 r564) (concat_windows r565 r566)) (concat_windows (concat_windows r567 r568) (concat_windows r569 (concat_windows r570 r571)))) (concat_windows (concat_windows (concat_windows r572 r573) (concat_windows r574 r575)) (concat_windows (concat_windows r576 r577) (concat_windows r578 (concat_windows r579 r594)))))) (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r595 r596) (concat_windows r597 r598)) (concat_windows (concat_windows r602 r603) (concat_windows r604 (concat_windows r607 r608)))) (concat_windows (concat_windows (concat_windows r609 r610) (concat_windows r612 r613)) (concat_windows (concat_windows r645 r677) (concat_windows r709 (concat_windows r741 r773))))) (concat_windows (concat_windows (concat_windows (concat_windows r784 r785) (concat_windows r786 r787)) (concat_windows (concat_windows r789 r790) (concat_windows r791 (concat_windows r793 r794)))) (concat_windows (concat_windows (concat_windows r826 r858) (concat_windows r890 r904)) (concat_windows (concat_windows r905 r906) (concat_windows r938 (concat_windows r970 r1002))))))))

#print axioms checked

end ThreeProblems.FCDeficit.Block0
