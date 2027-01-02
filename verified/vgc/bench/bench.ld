ENTRY(bench_arrival)
PHDRS { code PT_LOAD FLAGS(5); constants PT_LOAD FLAGS(4); state PT_LOAD FLAGS(6); }
SECTIONS {
 . = 0x10000;
 .text : { *(.text .text.*) } :code
 . = ALIGN(4);
 .rodata : { *(.rodata .rodata.* .srodata .srodata.*) } :constants
 . = ALIGN(4);
 .data : { *(.data .data.* .sdata .sdata.*) } :state
 . = ALIGN(4);
 .bss : { *(.bss .bss.* .sbss .sbss.* COMMON) } :state
 /DISCARD/ : { *(.init_array .init_array.* .fini_array .fini_array.* .eh_frame.* .eh_frame .comment) }
}
